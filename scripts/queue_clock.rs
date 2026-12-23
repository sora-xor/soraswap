// SPDX-License-Identifier: Apache-2.0
// Use a counter for Tokio's notification endpoint. The guarded State methods and
// their generation counter use the original source and real standard atomics.
use std::io::{self, BufRead};
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicU64, Ordering};

mod tokio {
    pub mod sync {
        #[derive(Default)]
        pub struct Notify(pub std::cell::Cell<usize>);

        impl Notify {
            pub fn notify_waiters(&self) {
                self.0.set(self.0.get() + 1);
            }
        }
    }
}

mod reviewed {
    use super::tokio;
    use std::sync::atomic::{AtomicU64, Ordering};

    // __CLOCK__
}

fn write(before: u64, unwind: bool) -> (Option<u64>, u64) {
    let generation = AtomicU64::new(before);
    let notify = tokio::sync::Notify::default();
    let mut owner = reviewed::StateViewPublication::new(&generation, &notify);
    let mut active = None;
    let attempt = panic::catch_unwind(AssertUnwindSafe(|| {
        let guard = owner.begin();
        active = Some(generation.load(Ordering::Acquire));
        assert_eq!(notify.0.get(), 0);
        if unwind {
            panic!("synthetic unwind while active");
        }
        drop(guard);
    }));
    let closed = generation.load(Ordering::Acquire);
    // An assertion inside the source is an invariant failure, never an
    // ordinary Result. Normalize only the two reviewed precondition panics.
    if let Err(payload) = attempt {
        let message = payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or("");
        let expected = if before % 2 == 1 {
            "State publication generation already active"
        } else if before == u64::MAX - 1 {
            "State publication generation exhausted"
        } else if unwind && active.is_some() {
            "synthetic unwind while active"
        } else {
            panic::resume_unwind(payload)
        };
        assert!(message.contains(expected), "unexpected panic: {message}");
    } else {
        assert!(!unwind);
    }
    assert_eq!(notify.0.get(), 0);
    drop(owner);
    assert_eq!(notify.0.get(), usize::from(active.is_some()));
    assert_eq!(generation.load(Ordering::Acquire), closed);
    (active, closed)
}

fn main() {
    // Silence only the known synthetic and precondition panics. Unexpected
    // failures still propagate through catch_unwind and fail the subprocess.
    let default = panic::take_hook();
    panic::set_hook(Box::new(move |info| {
        let msg = info.payload_as_str().unwrap_or("");
        if !msg.contains("State publication generation already active")
            && !msg.contains("State publication generation exhausted")
            && msg != "synthetic unwind while active"
        {
            default(info);
        }
    }));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let kind = fields.next().unwrap();
        let before = fields.next().unwrap().parse().unwrap();
        match kind {
            "pair" => {
                let after = fields.next().unwrap().parse().unwrap();
                println!(
                    "{}",
                    u8::from(reviewed::is_stable_state_view_generation(before, after))
                );
            }
            "write" => {
                let (active, closed) = write(before, false);
                if let Some(open) = active {
                    assert_eq!(write(before, true), (active, closed));
                    println!("{open} {closed}");
                } else {
                    println!("none {closed}");
                }
            }
            _ => panic!("unknown clock command"),
        }
        assert!(fields.next().is_none());
    }
}
