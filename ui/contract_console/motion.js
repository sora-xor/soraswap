/* Page motion, and the bridge between app.js and the 3D scenes. The console works the same without any of it. */

/* What the backdrop needs to know about the layout. `flash` counts seconds since the last pulse. */
const page = { place: 0, end: 0, height: window.innerHeight, flash: 99, stage: { x: 0.2, y: 0.5, radius: 120 } };

const stage = (() => {
  const calm = window.matchMedia("(prefers-reduced-motion: reduce)");
  const masthead = document.querySelector("#masthead");
  const sectionNav = document.querySelector("#section-nav");
  const hero = document.querySelector("#hero");
  const lanesScene = document.querySelector("#lanes-scene");
  const contractArt = document.querySelector("#contract-art");
  const motionToggle = document.querySelector("#motion-toggle");
  const outcome = document.querySelector("#request-status");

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

  // The space `scroll-padding-top` leaves between the bar and a section.
  const SECTION_GAP = 16;
  // The section the page is moving to.
  let goal = null;
  let expiry = 0;
  const art = { x: 0, y: 0, radius: 120 };

  function readScroll() {
    const { innerWidth: width, innerHeight: height, scrollY } = window;
    const rest = root.scrollHeight - height - scrollY;
    page.height = height;
    // The planet moves slower than the coins in front of it.
    page.stage = { x: (art.x / width) * 2 - 1, y: 1 - ((art.y - scrollY * 0.72) / height) * 2, radius: art.radius };
    page.end = ramp(1.6, 0, rest / height);
    page.place = clamp(scrollY / (height * 0.95)) + (scrollY > height * 2 ? page.end : 0);
    if (scrollY < height) hero.style.setProperty("--scroll", `${scrollY.toFixed(0)}px`);
  }

  function measure() {
    const box = lanesScene.getBoundingClientRect();
    art.x = box.left + box.width * 0.24;
    art.y = box.top + window.scrollY + box.height / 2;
    art.radius = Math.max(60, Math.min(box.height * 0.46, box.width * 0.24));
    root.style.setProperty("--bar", `${masthead.offsetHeight}px`);
    root.style.setProperty("--nav-row", `${sectionNav.offsetHeight}px`);
    readScroll();
    clock.refresh();
    goal?.scrollIntoView();
  }

  window.addEventListener("scroll", readScroll, { passive: true });
  window.addEventListener("resize", measure);
  const layout = new ResizeObserver(measure);
  for (const element of [document.body, masthead, hero]) layout.observe(element);

  /* The section being read is marked in the top bar. */

  const links = new Map([...sectionNav.querySelectorAll("a")].map((link) => [document.querySelector(link.hash), link]));

  /*
   * Data that arrives during a jump to a section moves the section, and can stop
   * the browser's scroll. So aim again when the layout changes or the scroll ends
   * short, for at most three seconds. Anything the reader does ends the jump.
   */
  function aim(section) {
    goal = section;
    clearTimeout(expiry);
    expiry = setTimeout(() => { goal = null; }, 3000);
  }
  for (const action of ["pointerdown", "wheel", "keydown"]) {
    window.addEventListener(action, () => { goal = null; }, { capture: true, passive: true });
  }
  for (const [section, link] of links) link.addEventListener("click", () => aim(section));
  window.addEventListener("scrollend", () => {
    if (!goal) return;
    const gap = goal.getBoundingClientRect().top - masthead.getBoundingClientRect().bottom;
    if (Math.abs(gap - SECTION_GAP) < 2) goal = null;
    else goal.scrollIntoView();
  });

  const reading = new IntersectionObserver(
    (entries) => {
      for (const { isIntersecting, target } of entries) {
        if (isIntersecting) links.get(target).setAttribute("aria-current", "true");
        else links.get(target).removeAttribute("aria-current");
      }
    },
    { rootMargin: "-45% 0px -54% 0px" },
  );
  for (const section of links.keys()) reading.observe(section);

  /* Light follows the mouse across a panel. */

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
    const panel = target instanceof Element && target.closest(".panel");
    if (!panel) return;
    const box = panel.getBoundingClientRect();
    panel.style.setProperty("--mx", `${(clientX - box.left).toFixed(0)}px`);
    panel.style.setProperty("--my", `${(clientY - box.top).toFixed(0)}px`);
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
    { rootMargin: "0px 0px -6% 0px" },
  );
  for (const panel of document.querySelectorAll(".panel.wide")) {
    if (panel.getBoundingClientRect().top < window.innerHeight) continue;
    panel.classList.add("waiting");
    arrivals.observe(panel);
  }

  /* An output with nothing in it takes one line, not a whole pane. */

  const outputs = [...document.querySelectorAll(".output-pane pre")];
  const weigh = (output) => output.classList.toggle("empty", output.textContent.trim() === "{}");
  const contents = new MutationObserver((records) => new Set(records.map(({ target }) => target)).forEach(weigh));
  for (const output of outputs) {
    weigh(output);
    contents.observe(output, { childList: true });
  }

  /* Scenes */

  root.classList.toggle("flat", !scenes);
  if (scenes) {
    scenes.showLanes(lanesScene);
    for (const sheet of document.querySelectorAll("canvas[data-scene]")) scenes.show(sheet.dataset.scene, sheet);
  }
  root.classList.toggle("no-world", !world.start(document.querySelector("#world"), page));
  measure();

  /* A request that succeeds sends one wave through the planet and the lanes. */

  let succeeded = false;
  new MutationObserver(() => {
    const success = outcome.classList.contains("success");
    if (success && !succeeded) {
      page.flash = 0;
      scenes?.wave();
    }
    succeeded = success;
  }).observe(outcome, { attributes: true, attributeFilter: ["class"] });

  return {
    /** Show the object of a contract's family, named by the first part of its key. */
    setContract(key) {
      const emblem = key && scenes?.emblem(key.split(".")[0]);
      if (emblem && contractArt.firstChild === emblem) return;
      contractArt.replaceChildren(...(emblem ? [emblem] : []));
    },
    setLanes: (list, chosen) => scenes?.setLanes(list, chosen),

    moveTo(section) {
      aim(section);
      section.scrollIntoView();
    },
  };
})();
