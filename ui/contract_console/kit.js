/* Shared maths, the page clock and a small WebGL2 toolkit for the cockpit's 3D scenes. Loaded before app.js. */

const root = document.documentElement;
const TAU = Math.PI * 2;

const clamp = (value, low = 0, high = 1) => Math.min(high, Math.max(low, value));
const mix = (a, b, t) => a + (b - a) * t;
const mixAll = (a, b, t) => a.map((value, index) => mix(value, b[index], t));
const fract = (value) => value - Math.floor(value);

/** Smooth step from 0 to 1 while `value` goes from `from` to `to`. */
const ramp = (from, to, value) => {
  const t = clamp((value - from) / (to - from));
  return t * t * (3 - 2 * t);
};

/** Move `value` toward `goal` at the same speed on any frame rate. */
const chase = (value, goal, speed, dt) => goal + (value - goal) * Math.exp(-speed * dt);

/** Repeatable random numbers, so every visit gets the same shapes. */
function seeded(seed) {
  let state = seed;
  return () => {
    state = (state + 0x6d2b79f5) | 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** An evenly spread point on the unit sphere. Any run of indexes covers it. */
function onSphere(index) {
  const y = 1 - 2 * fract(0.5 + index * 0.7548776662);
  const angle = TAU * fract(0.5 + index * 0.5698402909);
  const radius = Math.sqrt(1 - y * y);
  return [Math.cos(angle) * radius, y, Math.sin(angle) * radius];
}

/** Where the mouse is, in window pixels. `live` is false while it is away or a finger is used. */
const cursor = { x: 0, y: 0, live: false };

/*
 * One frame loop for the page. A scene runs only while its element is on
 * screen, and its time stops with it, so nothing jumps when it comes back.
 * With motion off, each scene is drawn once at its `still` time. The cockpit
 * stays open for hours, so frames drop to 30 a second when nobody is moving.
 */
const clock = (() => {
  const groups = new Map();
  let frame = 0;
  let last = 0;
  let slowFrames = 0;
  let stirred = 0;
  let odd = false;

  const isStill = () => root.classList.contains("still");

  const watcher = new IntersectionObserver(
    (entries) => {
      for (const { isIntersecting, target } of entries) {
        groups.get(target).seen = isIntersecting;
        target.classList.toggle("idle", !isIntersecting);
      }
      wake();
    },
    { rootMargin: "60px" },
  );

  function run(now) {
    frame = 0;
    const gap = (now - last) / 1000;
    last = now;
    if (gap < 0.25) slowFrames = gap > 0.03 ? slowFrames + 1 : Math.max(0, slowFrames - 2);
    if (slowFrames > 60) api.slow = true;
    odd = !odd;
    const skip = odd && now - stirred > 2500;
    for (const { seen, scenes } of groups.values()) {
      if (!seen) continue;
      for (const scene of scenes) {
        scene.wait += Math.min(gap, 0.05);
        if (skip || scene.wait < scene.gap) continue;
        scene.time += scene.wait;
        scene.step(scene.time, scene.wait);
        scene.wait = 0;
      }
    }
    wake();
  }

  function rest() {
    frame = 0;
    for (const { seen, scenes } of groups.values()) {
      if (seen) for (const scene of scenes) scene.step(scene.still, 10);
    }
  }

  function wake() {
    if (frame || document.hidden) return;
    if (isStill()) frame = requestAnimationFrame(rest);
    else if ([...groups.values()].some((group) => group.seen)) frame = requestAnimationFrame(run);
  }

  /** Redraw after a change. The loop already does this while motion is on. */
  function refresh() {
    if (isStill()) wake();
  }

  function add(element, step, { rate = 60, still = 0, start = 0 } = {}) {
    if (!groups.has(element)) {
      groups.set(element, { seen: false, scenes: [] });
      watcher.observe(element);
    }
    groups.get(element).scenes.push({ step, still, time: start, wait: 0, gap: rate < 60 ? 1 / rate - 0.004 : 0 });
  }

  function stir() {
    stirred = performance.now();
    refresh();
  }

  document.addEventListener("visibilitychange", wake);
  window.addEventListener("scroll", stir, { passive: true });
  window.addEventListener("resize", stir);
  window.addEventListener(
    "pointermove",
    (event) => {
      Object.assign(cursor, { x: event.clientX, y: event.clientY, live: event.pointerType !== "touch" });
      if (!isStill()) stir();
    },
    { passive: true },
  );
  root.addEventListener("pointerleave", () => (cursor.live = false));

  const api = { add, refresh, stir, wake, isStill, slow: false };
  return api;
})();

/* Matrices are column-major, as WebGL expects. */

const mat = {
  multiply(a, b) {
    const out = new Float32Array(16);
    for (let column = 0; column < 4; column += 1) {
      for (let row = 0; row < 4; row += 1) {
        for (let k = 0; k < 4; k += 1) out[column * 4 + row] += a[k * 4 + row] * b[column * 4 + k];
      }
    }
    return out;
  },

  /** `shift` moves the vanishing point, so a subject can sit off centre without distortion. */
  perspective(fov, aspect, near, far, shift = [0, 0]) {
    const f = 1 / Math.tan(fov / 2);
    // prettier-ignore
    return new Float32Array([
      f / aspect, 0, 0, 0,
      0, f, 0, 0,
      -shift[0], -shift[1], (far + near) / (near - far), -1,
      0, 0, (2 * far * near) / (near - far), 0,
    ]);
  },

  look(eye, aim) {
    const unit = (v) => {
      const size = Math.hypot(...v) || 1;
      return v.map((value) => value / size);
    };
    const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
    const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    const z = unit([eye[0] - aim[0], eye[1] - aim[1], eye[2] - aim[2]]);
    const x = unit(cross([0, 1, 0], z));
    const y = cross(z, x);
    // prettier-ignore
    return new Float32Array([
      x[0], y[0], z[0], 0,
      x[1], y[1], z[1], 0,
      x[2], y[2], z[2], 0,
      -dot(x, eye), -dot(y, eye), -dot(z, eye), 1,
    ]);
  },

  /** Scale, then turn around x, y and z, then move. */
  place([px, py, pz] = [0, 0, 0], [rx, ry, rz] = [0, 0, 0], size = 1) {
    const [sx, sy, sz] = Array.isArray(size) ? size : [size, size, size];
    const [a, b, c, d, e, f] = [Math.cos(rx), Math.sin(rx), Math.cos(ry), Math.sin(ry), Math.cos(rz), Math.sin(rz)];
    // prettier-ignore
    return new Float32Array([
      e * c * sx, f * c * sx, -d * sx, 0,
      (e * d * b - f * a) * sy, (f * d * b + e * a) * sy, c * b * sy, 0,
      (e * d * a + f * b) * sz, (f * d * a - e * b) * sz, c * a * sz, 0,
      px, py, pz, 1,
    ]);
  },
};

/** A WebGL2 context, or null where frames would be drawn by the CPU. Trading matters more than scenery. */
const openGl = (canvas, options) =>
  canvas.getContext("webgl2", { alpha: true, powerPreference: "high-performance", failIfMajorPerformanceCaveat: true, ...options });

function createProgram(gl, vertex, fragment) {
  const program = gl.createProgram();
  for (const [type, source] of [
    [gl.VERTEX_SHADER, vertex],
    [gl.FRAGMENT_SHADER, fragment],
  ]) {
    const shader = gl.createShader(type);
    gl.shaderSource(shader, `#version 300 es\nprecision highp float;\n${source}`);
    gl.compileShader(shader);
    if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS) && !gl.isContextLost()) {
      throw new Error(gl.getShaderInfoLog(shader));
    }
    gl.attachShader(program, shader);
  }
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(program));

  const setters = {
    [gl.FLOAT]: "uniform1f",
    [gl.FLOAT_VEC2]: "uniform2fv",
    [gl.FLOAT_VEC3]: "uniform3fv",
    [gl.FLOAT_VEC4]: "uniform4fv",
    [gl.SAMPLER_2D]: "uniform1i",
  };
  const uniforms = {};
  for (let index = 0; index < gl.getProgramParameter(program, gl.ACTIVE_UNIFORMS); index += 1) {
    const { name, type } = gl.getActiveUniform(program, index);
    const place = gl.getUniformLocation(program, name);
    uniforms[name] =
      type === gl.FLOAT_MAT4
        ? (value) => gl.uniformMatrix4fv(place, false, value)
        : (value) => gl[setters[type]](place, value);
  }

  return {
    use: () => gl.useProgram(program),
    set(values) {
      for (const name in values) uniforms[name]?.(values[name]);
    },
  };
}

/** Wine, red, ember and paper, picked by a tone from 0 to 1. Used by every point cloud. */
const paletteSource = `
  vec3 palette(float tone) {
    vec3 color = mix(vec3(0.36, 0.02, 0.07), vec3(0.95, 0.12, 0.19), smoothstep(0.0, 0.4, tone));
    color = mix(color, vec3(1.0, 0.45, 0.3), smoothstep(0.35, 0.72, tone));
    return mix(color, vec3(1.0, 0.93, 0.88), smoothstep(0.7, 1.0, tone));
  }
`;

/** Round grain with a camera-like blur: sharp in the focal plane, a wide soft disc away from it. */
const grainSource = `
  uniform float tall, grain, focus, aperture;

  float expose(float far, float bulk, out float soft) {
    float sharp = tall * grain * bulk / far;
    float blur = tall * aperture * abs(1.0 / focus - 1.0 / far);
    float wide = sqrt(sharp * sharp + blur * blur);
    float shown = clamp(wide, 1.3, tall * 0.045);
    gl_PointSize = shown;
    soft = clamp(blur / max(wide, 0.001), 0.0, 1.0);
    float spread = sharp / shown;
    return min(1.6, spread * mix(spread, 1.0, 0.35)) * smoothstep(0.3, 2.4, far);
  }
`;

const grainFragment = `
  in vec3 color;
  in float soft;
  out vec4 pixel;

  void main() {
    float away = length(gl_PointCoord - 0.5) * 2.0;
    float cover = smoothstep(1.0, mix(0.35, 0.75, soft), away);
    vec3 light = color * cover;
    pixel = vec4(light, max(light.r, max(light.g, light.b)));
  }
`;

/** Match a canvas to its box. Returns false while the box has no size. */
function fitCanvas(canvas, width, height, density) {
  const w = Math.round(width * density);
  const h = Math.round(height * density);
  if (!w || !h) return false;
  if (canvas.width !== w) canvas.width = w;
  if (canvas.height !== h) canvas.height = h;
  return true;
}
