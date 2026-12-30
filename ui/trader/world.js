/*
 * The point cloud behind the cockpit. A planet of points stands behind the pair,
 * then turns into a landscape of liquidity and a field of dust as you scroll.
 */

const world = (() => {
  /* A point is x, y, z and a code: the whole part is how it moves, the rest is its tone. */
  const SEA = 0;
  const DUST = 1;
  const PLANET = 2;
  const RING = 3;
  const point = (x, y, z, kind, tone) => [x, y, z, kind + clamp(tone) * 0.98];

  const small = window.matchMedia("(max-width: 700px)").matches;
  const count = small ? 14000 : 42000;
  const random = seeded(20261230);
  const around = (size) => (random() - 0.5) * 2 * size;

  function build(place) {
    const points = new Float32Array(count * 4);
    for (let index = 0; index < count; index += 1) points.set(place(index, random()), index * 4);
    return points;
  }

  const dust = (width, height, near, far) =>
    point(around(width), around(height), mix(near, far, random()), DUST, 0.1 + random() ** 3 * 0.9);

  /** Liquidity piled up in price bins, highest around the active one. */
  function pool(floor, width, near, far, peak) {
    const x = around(width);
    const z = mix(near, far, random());
    const row = Math.round(x * 3.4) / 3.4;
    const pile = peak * Math.exp(-((row / 3.4) ** 2)) * Math.exp(-(((z + 3) / 4) ** 2));
    return point(row + around(0.03), floor + pile, z, SEA, 0.1 + (pile / peak) * 0.5 + random() * 0.12);
  }

  const planet = () =>
    build((index, part) => {
      if (part < 0.46) {
        const [x, y, z] = onSphere(index);
        const radius = random() < 0.9 ? 2 : 2 + random() ** 2 * 0.6;
        return point(x * radius, y * radius, z * radius, PLANET, 0.34 + random() * 0.16);
      }
      if (part < 0.68) {
        const radius = 2.7 + random() ** 1.6 * 2.2;
        const angle = random() * TAU;
        const lane = Math.sin(radius * 19) * 0.5 + 0.5;
        return point(Math.cos(angle) * radius, around(0.04), Math.sin(angle) * radius, RING, 0.2 + lane * 0.5 * random() + random() ** 9);
      }
      if (part < 0.94) return pool(-6.4, 15, 7, -16, 2.2);
      return dust(14, 9, 7, -14);
    });

  const market = () => build((index, part) => (part > 0.9 ? dust(12, 7, 6, -12) : pool(-3, 12, 6, -13, 3.6)));

  const drift = () => build(() => dust(12, 10, 7, -18));

  const vertex = `
    layout(location = 0) in vec4 from;
    layout(location = 1) in vec4 to;
    layout(location = 2) in float seed;
    uniform mat4 view, lens;
    uniform vec3 eye;
    uniform float time, blend, light, warm, ratio, flash;
    uniform vec2 pointer;
    out vec3 color;
    out float soft;
    ${paletteSource}
    ${grainSource}

    vec3 turn(vec3 p, float angle) {
      float c = cos(angle), s = sin(angle);
      return vec3(c * p.x + s * p.z, p.y, c * p.z - s * p.x);
    }

    vec3 act(vec4 code, out float tone, out float lit) {
      float kind = floor(code.w);
      vec3 p = code.xyz;
      tone = fract(code.w);
      lit = 1.0;

      if (kind < 0.5) {
        float swell = sin(p.x * 0.8 + time * 0.7) * sin(p.z * 0.7 - time * 0.5);
        float chop = sin(p.x * 2.9 - time * 1.2 + p.z * 1.6) * 0.5 + sin(p.z * 4.1 + time * 1.5 + p.x) * 0.5;
        // News spreads over the water as one ring.
        float ring = exp(-pow((length(p.xz) - flash * 9.0) * 0.8, 2.0)) * exp(-flash * 1.1);
        p.y += swell * 0.13 + chop * 0.05 + ring * 0.7;
        lit = 0.6 + 0.35 * swell + 0.4 * chop + ring * 2.0;
        tone = clamp(tone + chop * 0.08 + ring * 0.5, 0.0, 1.0);
      } else if (kind < 1.5) {
        p += 0.4 * sin(time * vec3(0.23, 0.19, 0.15) + seed * vec3(41.0, 73.0, 97.0));
        lit = 0.4 + 0.5 * sin(time * (0.4 + seed) + seed * 60.0);
      } else if (kind < 2.5) {
        float radius = length(p);
        vec3 n = turn(p / radius, time * 0.09);
        float boil = sin(n.x * 3.1 + time * 0.45 + 2.0 * sin(n.y * 2.7 - time * 0.3)) * sin(n.z * 3.7 - time * 0.35 + n.y * 2.0);
        float fine = sin(n.x * 9.0 + time * 0.7 + boil * 3.0) * sin(n.y * 11.0 - time * 0.6) * sin(n.z * 10.0 + boil * 2.0);
        float facing = dot(n, normalize(eye));
        float wave = exp(-pow((facing - 1.0 + flash * 1.1) * 4.5, 2.0)) * exp(-flash * 0.9);
        p = n * radius * (1.0 + boil * 0.05 + fine * 0.035 + wave * 0.16);
        tone = clamp(tone + boil * 0.24 + fine * 0.3 + wave * 0.5, 0.0, 1.0);
        float day = max(dot(n, normalize(vec3(-0.55, 0.6, 0.6))), 0.0);
        lit = smoothstep(-0.1, 0.45, facing) * (0.16 + 0.95 * day) + 0.8 * pow(1.0 - abs(facing), 3.0) + wave;
      } else {
        float radius = length(p.xz);
        p = turn(p, time * 0.9 / pow(radius, 1.5));
        float c = cos(0.42), s = sin(0.42);
        p.yz = vec2(c * p.y - s * p.z, s * p.y + c * p.z);
        c = cos(-0.3); s = sin(-0.3);
        p.xy = vec2(c * p.x - s * p.y, s * p.x + c * p.y);
        lit = 0.75;
      }
      return p;
    }

    void main() {
      float toneA, toneB, litA, litB;
      vec3 a = act(from, toneA, litA);
      vec3 b = act(to, toneB, litB);
      float k = smoothstep(0.0, 1.0, clamp(blend * 1.7 - seed * 0.7, 0.0, 1.0));
      vec3 p = mix(a, b, k);
      float flight = 4.0 * k * (1.0 - k);
      p += flight * 0.9 * sin(p.yzx * vec3(1.1, 0.9, 1.2) + seed * vec3(9.0, 7.0, 8.0) + time * 0.5);

      vec4 seen = view * vec4(p, 1.0);
      gl_Position = lens * seen;
      float far = max(-seen.z, 0.05);
      float bright = expose(far, 1.15, soft);

      // The cloud opens around the pointer. Near points move further, as they would in front of a lens.
      vec2 away = gl_Position.xy / gl_Position.w - pointer;
      away.x *= ratio;
      float push = warm * exp(-dot(away, away) * 26.0);
      vec2 shove = normalize(away + 0.0001) * push * 0.07 * clamp(focus / far, 0.4, 2.0);
      gl_Position.xy += shove * vec2(1.0 / ratio, 1.0) * gl_Position.w;

      float tone = clamp(mix(toneA, toneB, k) + push * 0.35, 0.0, 1.0);
      color = palette(tone) * max(mix(litA, litB, k), 0.0) * bright * light * (1.0 + flight * 0.35);
    }
  `;

  /* Where the camera stands for each shape. `page` holds what motion.js measures from the layout. */
  const views = [
    {
      make: planet,
      // The planet keeps its place behind the coins and scrolls slower than the page.
      eye: (page) => [0, 0.3, page.height / (Math.tan(0.4) * page.stage.radius)],
      shift: (page) => [page.stage.x, page.stage.y],
      light: 0.9,
    },
    { make: market, eye: (page) => [0, 1.6 - page.place * 0.8, 9 - page.place * 1.4], light: 0.8 },
    { make: drift, eye: (page) => [0, 2 - page.end * 4, 9 - page.end * 3], light: 0.8 },
  ];

  function start(canvas, page) {
    const gl = openGl(canvas, { antialias: false, depth: false });
    if (!gl) return false;
    let program;
    try {
      program = createProgram(gl, vertex, grainFragment);
    } catch (error) {
      console.warn("The backdrop could not start.", error);
      return false;
    }

    const load = (data) => {
      const buffer = gl.createBuffer();
      gl.bindBuffer(gl.ARRAY_BUFFER, buffer);
      gl.bufferData(gl.ARRAY_BUFFER, data, gl.STATIC_DRAW);
      return buffer;
    };
    const attach = (place, buffer, size) => {
      gl.bindBuffer(gl.ARRAY_BUFFER, buffer);
      gl.enableVertexAttribArray(place);
      gl.vertexAttribPointer(place, size, gl.FLOAT, false, 0, 0);
    };
    const shape = (view) => (view.buffer ??= load(view.make()));
    attach(2, load(Float32Array.from({ length: count }, random)), 1);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE);
    program.use();

    let [leanX, leanY, warm, place, end] = [0, 0, 0, 0, 0];
    let bound = -1;

    clock.add(
      document.body,
      (time, dt) => {
        const density = Math.min(window.devicePixelRatio || 1, clock.slow ? 1 : 1.5);
        if (!fitCanvas(canvas, window.innerWidth, window.innerHeight, density)) return;
        gl.viewport(0, 0, canvas.width, canvas.height);

        const x = (cursor.x / window.innerWidth) * 2 - 1;
        const y = (cursor.y / window.innerHeight) * 2 - 1;
        const live = cursor.live && !clock.isStill();
        leanX = chase(leanX, live ? x : 0, 3, dt);
        leanY = chase(leanY, live ? y : 0, 3, dt);
        warm = chase(warm, live ? 1 : 0, 4, dt);
        place = chase(place, clamp(page.place, 0, views.length - 1), 8, dt);
        end = chase(end, page.end, 8, dt);
        page.flash += Math.min(dt, 0.05);
        const now = { ...page, place, end };

        const index = Math.min(Math.floor(place), views.length - 2);
        const [a, b] = [views[index], views[index + 1]];
        if (bound !== index) {
          bound = index;
          attach(0, shape(a), 4);
          attach(1, shape(b), 4);
        }
        const blend = place - index;
        const glide = ramp(0, 1, blend);
        const shift = mixAll(a.shift?.(now) || [0, 0], b.shift?.(now) || [0, 0], glide);
        const eye = mixAll(a.eye(now), b.eye(now), glide);
        const reach = Math.hypot(...eye);
        eye[0] += leanX * reach * 0.07;
        eye[1] -= leanY * reach * 0.04;

        gl.clear(gl.COLOR_BUFFER_BIT);
        program.set({
          view: mat.look(eye, [0, 0, 0]),
          lens: mat.perspective(0.8, canvas.width / canvas.height, 0.05, 90, shift),
          eye,
          time,
          blend,
          light: mix(a.light, b.light, glide) * (small ? 1.1 : 1),
          pointer: [x, -y],
          warm,
          ratio: canvas.width / canvas.height,
          flash: page.flash,
          tall: canvas.height,
          grain: small ? 0.024 : 0.02,
          focus: reach,
          aperture: 0.06,
        });
        gl.drawArrays(gl.POINTS, 0, clock.slow ? count >> 1 : count);
      },
      { still: 12 },
    );

    canvas.addEventListener("webglcontextlost", () => canvas.remove());
    return true;
  }

  return { start };
})();
