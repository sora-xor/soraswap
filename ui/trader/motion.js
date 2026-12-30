/* Page motion, and the bridge between app.js and the 3D scenes. Trading works the same without any of it. */

/* What the backdrop needs to know about the layout. `flash` counts seconds since the last pulse. */
const page = { place: 0, end: 0, height: window.innerHeight, flash: 99, stage: { x: 0.2, y: 0.5, radius: 120 } };

const stage = (() => {
  const calm = window.matchMedia("(prefers-reduced-motion: reduce)");
  const masthead = document.querySelector("#masthead");
  const pairStage = document.querySelector("#pair-stage");
  const pairScene = document.querySelector("#pair-scene");
  const motionToggle = document.querySelector("#motion-toggle");
  const tradeOutcome = document.querySelector("#trade-result");

  /* Motion switch. The device setting decides at first; the choice lasts until the page reloads. */

  function setMotion(on) {
    root.classList.toggle("still", !on);
    motionToggle.setAttribute("aria-pressed", String(on));
    clock.wake();
  }
  motionToggle.addEventListener("click", () => setMotion(clock.isStill()));
  calm.addEventListener("change", () => setMotion(!calm.matches));
  setMotion(!calm.matches);

  /* Layout */

  const narrow = window.matchMedia("(max-width: 1120px)");
  const art = { x: 0, y: 0, radius: 120 };

  function readScroll() {
    const { innerWidth: width, innerHeight: height, scrollY } = window;
    const rest = root.scrollHeight - height - scrollY;
    page.height = height;
    // The planet moves slower than the coins in front of it.
    page.stage = { x: (art.x / width) * 2 - 1, y: 1 - ((art.y - scrollY * 0.72) / height) * 2, radius: art.radius };
    // On narrow screens the ticket comes first and the coins stand alone further down.
    page.place = (narrow.matches ? 1 : clamp(scrollY / (height * 0.95))) + (rest < height * 1.6 && scrollY > height * 2 ? ramp(1.6, 0.5, rest / height) : 0);
    page.end = ramp(1.6, 0, rest / height);
    if (scrollY < height) pairStage.style.setProperty("--scroll", narrow.matches ? "0px" : `${scrollY.toFixed(0)}px`);
  }

  function measure() {
    const box = pairScene.getBoundingClientRect();
    art.x = box.left + box.width / 2;
    art.y = box.top + window.scrollY + box.height / 2;
    art.radius = Math.max(60, Math.min(box.height * 0.42, box.width * 0.27));
    root.style.setProperty("--bar", `${masthead.offsetHeight}px`);
    readScroll();
    clock.refresh();
  }

  window.addEventListener("scroll", readScroll, { passive: true });
  window.addEventListener("resize", measure);
  const layout = new ResizeObserver(measure);
  for (const element of [document.body, masthead, pairStage]) layout.observe(element);
  measure();

  /* Light and tilt follow the mouse across a panel or a card. */

  let queued = null;
  window.addEventListener(
    "pointermove",
    (event) => {
      if (event.pointerType === "touch" || clock.isStill()) return;
      if (!queued) requestAnimationFrame(light);
      queued = event;
    },
    { passive: true },
  );

  function light() {
    const { target, clientX, clientY } = queued;
    queued = null;
    if (!(target instanceof Element)) return;
    for (const element of [target.closest(".surface"), target.closest(".module-card")]) {
      if (!element) continue;
      const box = element.getBoundingClientRect();
      const [x, y] = [clientX - box.left, clientY - box.top];
      element.style.setProperty("--mx", `${x.toFixed(0)}px`);
      element.style.setProperty("--my", `${y.toFixed(0)}px`);
      if (element.matches("button")) {
        element.style.setProperty("--tilt-x", `${((0.5 - y / box.height) * 7).toFixed(2)}deg`);
        element.style.setProperty("--tilt-y", `${((x / box.width - 0.5) * 9).toFixed(2)}deg`);
      }
    }
  }

  /* Panels below the fold come forward as they arrive. */

  const arrivals = new IntersectionObserver(
    (entries) => {
      for (const { isIntersecting, target } of entries) {
        if (!isIntersecting) continue;
        target.classList.remove("waiting");
        arrivals.unobserve(target);
      }
    },
    { rootMargin: "0px 0px -8% 0px" },
  );
  for (const panel of document.querySelectorAll(".center-stage > .surface")) {
    if (panel.getBoundingClientRect().top < window.innerHeight) continue;
    panel.classList.add("waiting");
    arrivals.observe(panel);
  }

  /* A figure glows for a moment when it changes. */

  const figures = new Map();
  const changes = new MutationObserver((records) => {
    for (const element of new Set(records.map(({ target }) => target))) {
      const [before, now] = [figures.get(element), element.textContent];
      figures.set(element, now);
      if (before === now || before === "-" || now === "-") continue;
      element.classList.remove("changed");
      void element.offsetWidth;
      element.classList.add("changed");
    }
  });
  for (const element of document.querySelectorAll(".metric-cell strong, .insight-cell strong")) {
    figures.set(element, element.textContent);
    changes.observe(element, { childList: true });
  }

  /* Scenes */

  root.classList.toggle("flat", !studio);
  if (studio) {
    studio.showPair(pairScene);
    studio.showChart(document.querySelector("#chart-scene"));
  }
  root.classList.toggle("no-world", !world.start(document.querySelector("#world"), page));

  /** One wave through the planet and a turn of the coins. For things that really happened. */
  function pulse() {
    page.flash = 0;
    studio?.spin();
  }

  let succeeded = false;
  new MutationObserver(() => {
    const success = tradeOutcome.classList.contains("success");
    if (success && !succeeded) pulse();
    succeeded = success;
  }).observe(tradeOutcome, { attributes: true, attributeFilter: ["class"] });

  return {
    pulse,
    emblem: (key, place) => studio?.emblem(key, place) ?? null,
    setPair: (base, quote) => studio?.setPair(base, quote),
    setChart: (view) => studio?.setChart(view),
    focusChart: (x) => studio?.focusChart(x),
  };
})();
