/*
 * The cockpit's 3D scenes. One WebGL context renders them all, and each finished
 * frame is copied into the 2D canvas that sits in the layout.
 */

const RED = [0.93, 0.13, 0.2];
const EMBER = [1, 0.42, 0.31];
const PAPER = [1, 0.95, 0.92];
const NIGHT = [0.1, 0.03, 0.045];
const WINE = [0.36, 0.04, 0.09];
/* The same teal and rose as --buy and --sell. */
const BUY = [0.09, 0.64, 0.66];
const SELL = [0.94, 0.31, 0.42];

/** A growing list of points that is refilled every frame. */
class Cloud {
  constructor(room) {
    this.data = new Float32Array(room * 4);
    this.size = 0;
  }

  clear() {
    this.size = 0;
    return this;
  }

  add(x, y, z, tone) {
    if (this.size * 4 >= this.data.length) return;
    this.data.set([x, y, z, tone], this.size * 4);
    this.size += 1;
  }
}

/** Null where WebGL2 or a graphics card is missing. The cockpit then shows its flat chart and no scenery. */
const studio = (() => {
  const canvas = document.createElement("canvas");
  const gl = openGl(canvas, { antialias: true });
  if (!gl) return null;
  const FOV = 0.5;

  const meshVertex = `
    layout(location = 0) in vec3 spot;
    layout(location = 1) in vec3 facing;
    layout(location = 2) in vec2 at;
    layout(location = 3) in vec3 move;
    layout(location = 4) in vec3 stretch;
    layout(location = 5) in vec4 paint;
    uniform mat4 model, view, lens;
    uniform float post;
    out vec3 place, normal;
    out vec2 map;
    out vec4 tint;

    void main() {
      // Posts keep round ends at any height: at.y says which end a vertex belongs to.
      vec3 p = post > 0.5
        ? vec3(spot.x * stretch.x, at.y * stretch.y + spot.y * stretch.x, spot.z * stretch.z)
        : spot * stretch;
      vec4 world = model * vec4(p + move, 1.0);
      place = world.xyz;
      normal = mat3(model) * (post > 0.5 ? facing : facing / stretch);
      map = at;
      tint = paint;
      gl_Position = lens * view * world;
    }
  `;

  /* A dark studio: a paper-white softbox above, an ember strip on the right, a red one behind. */
  const meshFragment = `
    in vec3 place, normal;
    in vec2 map;
    in vec4 tint;
    uniform vec3 eye, ink;
    uniform float metal, rough, marked, ground;
    uniform sampler2D mark;
    out vec4 pixel;

    float panel(vec3 ray, vec3 aim, vec2 size, float soft) {
      vec3 side = normalize(cross(vec3(0.0, 1.0, 0.0), aim));
      float front = dot(ray, aim);
      vec2 q = abs(vec2(dot(ray, side), dot(ray, cross(aim, side))) / max(front, 0.001)) - size;
      return step(0.0, front) * smoothstep(soft, -soft, max(q.x, q.y));
    }

    vec3 room(vec3 ray) {
      float soft = 0.04 + rough * 0.9;
      vec3 light = mix(vec3(0.05, 0.008, 0.014), vec3(0.11, 0.035, 0.045), ray.y * 0.5 + 0.5);
      light += vec3(1.0, 0.93, 0.9) * 3.4 * panel(ray, normalize(vec3(-0.5, 0.8, 0.5)), vec2(0.5, 0.2), soft);
      light += vec3(1.0, 0.36, 0.24) * 2.6 * panel(ray, normalize(vec3(1.0, 0.12, 0.2)), vec2(0.12, 0.9), soft);
      light += vec3(0.95, 0.1, 0.18) * 2.0 * panel(ray, normalize(vec3(-1.0, -0.1, -0.35)), vec2(0.2, 0.8), soft);
      return light + vec3(0.5, 0.04, 0.08) * smoothstep(0.1, -1.0, ray.y);
    }

    void main() {
      if (place.y < ground) discard;
      vec3 n = normalize(normal);
      vec3 v = normalize(eye - place);
      vec3 base = pow(tint.rgb, vec3(2.2));

      if (marked > 0.5) {
        float raised = texture(mark, map).r;
        n = normalize(n - 0.8 * (normalize(dFdx(place)) * dFdx(raised) + normalize(dFdy(place)) * dFdy(raised)));
        base = mix(base, pow(ink, vec3(2.2)), raised);
      }

      float front = max(dot(n, v), 0.0);
      float key = max(dot(n, normalize(vec3(-0.5, 0.8, 0.5))), 0.0);
      float side = max(dot(n, normalize(vec3(1.0, 0.12, 0.2))), 0.0);
      float shine = mix(0.09, 0.7, metal);
      shine += (1.0 - shine) * pow(1.0 - front, 4.0) * (1.0 - rough * 0.6);

      // Light falls off quickly toward the floor, so round things read as round.
      vec3 color = base * (0.05 + 1.15 * key * key + 0.25 * key + vec3(0.7, 0.2, 0.12) * side * side);
      color *= (1.0 - metal * 0.8) * mix(0.6, 1.0, front);
      color += room(reflect(-v, n)) * shine * mix(vec3(1.0), base * 1.7 + 0.06, metal);
      color += base * tint.a;
      color /= 1.0 + color * 0.3;
      pixel = vec4(pow(color, vec3(1.0 / 2.2)), 1.0);
    }
  `;

  const dotVertex = `
    layout(location = 0) in vec4 spot;
    uniform mat4 model, view, lens;
    uniform float light;
    out vec3 color;
    out float soft;
    ${paletteSource}
    ${grainSource}

    void main() {
      vec4 seen = view * model * vec4(spot.xyz, 1.0);
      gl_Position = lens * seen;
      color = palette(spot.w) * expose(max(-seen.z, 0.05), 1.0, soft) * light;
    }
  `;

  let meshProgram;
  let dotProgram;
  try {
    meshProgram = createProgram(gl, meshVertex, meshFragment);
    dotProgram = createProgram(gl, dotVertex, grainFragment);
  } catch (error) {
    console.warn("The 3D scenes could not start.", error);
    return null;
  }

  /* Geometry */

  function geometry(rings, columns, vertexAt) {
    const vertices = [];
    const indexes = [];
    let base = 0;
    for (const ring of rings) {
      ring.forEach((entry, row) => {
        for (let column = 0; column <= columns; column += 1) vertices.push(...vertexAt(entry, column / columns));
        if (!row) return;
        for (let column = 0; column < columns; column += 1) {
          const a = base + (row - 1) * (columns + 1) + column;
          const b = a + columns + 1;
          indexes.push(a, b, a + 1, a + 1, b, b + 1);
        }
      });
      base += ring.length * (columns + 1);
    }
    const vao = gl.createVertexArray();
    gl.bindVertexArray(vao);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(vertices), gl.STATIC_DRAW);
    [3, 3, 2].forEach((size, place) => {
      gl.enableVertexAttribArray(place);
      gl.vertexAttribPointer(place, size, gl.FLOAT, false, 32, [0, 12, 24][place]);
    });
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint16Array(indexes), gl.STATIC_DRAW);
    gl.bindVertexArray(null);
    return { vao, length: indexes.length };
  }

  /** Spin a profile around y. Entries are radius, height and the normal's two parts. */
  const lathe = (profile, columns, mapAt) =>
    geometry(profile, columns, ([radius, y, nr, ny, extra], turn) => {
      const [c, s] = [Math.cos(turn * TAU), Math.sin(turn * TAU)];
      return [radius * c, y, radius * s, nr * c, ny, nr * s, ...mapAt(radius * c, y, radius * s, extra)];
    });

  const arc = (steps, from, to, make) =>
    Array.from({ length: steps + 1 }, (_, index) => {
      const angle = mix(from, to, index / steps) * TAU;
      return make(Math.sin(angle), Math.cos(angle));
    });

  const ball = lathe([arc(40, 0, 0.5, (s, c) => [s, c, s, c])], 56, (x, y) => [x * 0.5 + 0.5, 0.5 - y * 0.5]);

  const coin = (() => {
    const h = 0.13;
    const half = [
      [[0, h - 0.03, 0, 1], [0.78, h - 0.03, 0, 1]],
      [[0.78, h - 0.03, -0.7, 0.7], [0.82, h, -0.7, 0.7]],
      [[0.82, h, 0, 1], [0.95, h, 0, 1]],
      arc(6, 0, 0.25, (s, c) => [0.95 + 0.05 * s, h - 0.05 + 0.05 * c, s, c]),
    ];
    const below = half.map((ring) => ring.map(([r, y, nr, ny]) => [r, -y, nr, -ny]).reverse()).reverse();
    const side = [[1, h - 0.05, 1, 0], [1, 0.05 - h, 1, 0]];
    return lathe([...half, side, ...below], 64, (x, y, z) => [(y > 0 ? x : -x) * 0.5 + 0.5, z * 0.5 + 0.5]);
  })();

  const post = lathe(
    [
      [
        ...arc(8, 0, 0.25, (s, c) => [s, c, s, c, 1]),
        ...arc(8, 0.25, 0.5, (s, c) => [s, c, s, c, 0]),
      ],
    ],
    24,
    (x, y, z, end) => [0, end],
  );

  const hoop = lathe([arc(20, 0, 1, (s, c) => [1 + 0.07 * s, 0.07 * c, s, c])], 88, () => [0, 0]);

  /* Raised marks, drawn as white on black. */

  const marks = new Map();
  function addMark(name, draw) {
    const sheet = document.createElement("canvas");
    sheet.width = sheet.height = 512;
    const pen = sheet.getContext("2d");
    pen.fillRect(0, 0, 512, 512);
    pen.fillStyle = "#fff";
    draw(pen);
    const texture = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_2D, texture);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, sheet);
    gl.generateMipmap(gl.TEXTURE_2D);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);
    marks.set(name, texture);
  }

  /** The name of a mark. Any token symbol gets one, set in type that fits the coin. */
  function mark(name) {
    if (!marks.has(name)) {
      const word = name.length > 8 ? `${name.slice(0, 7)}…` : name;
      addMark(name, (pen) => {
        const type = (size) => `700 ${size}px Sora, "Avenir Next", system-ui, sans-serif`;
        pen.font = type(100);
        pen.font = type(Math.min(170, 33000 / pen.measureText(word).width));
        pen.textAlign = "center";
        pen.textBaseline = "middle";
        pen.fillText(word, 256, 262);
      });
    }
    return name;
  }

  function drawToken() {
    addMark("XOR", (pen) => {
      pen.translate(46, 46);
      pen.scale(2.1, 2.1);
      pen.arc(100, 100, 99, 0, TAU);
      pen.fill();
      pen.fillStyle = "#000";
      pen.fill(new Path2D("M52.4 188c14.2 7.7 30.4 12 47.6 12s33.5-4.4 47.6-12L100 117z"));
      pen.fill(
        new Path2D(
          "M38.9 99.9V83.4h52.9V66.5H38.9V50.1h122.3v16.4h-52.9v16.9h52.9v16.4h-52.9l53.1 79.1c23.5-18.3 38.7-46.9 38.7-79C200 44.8 155.2 0 100 0S0 44.8 0 100c0 32.1 15.1 60.7 38.7 79l53.1-79.1z",
        ),
      );
    });
  }

  /* Drawing */

  const copyBuffer = gl.createBuffer();
  const dotBuffer = gl.createBuffer();
  const dotVao = gl.createVertexArray();
  gl.bindVertexArray(dotVao);
  gl.bindBuffer(gl.ARRAY_BUFFER, dotBuffer);
  gl.enableVertexAttribArray(0);
  gl.vertexAttribPointer(0, 4, gl.FLOAT, false, 0, 0);
  gl.bindVertexArray(null);
  function mesh(shape, { at, turn, size, copies, tint = RED, glow = 0, rough = 0.2, metal = 0, mark: sign, ink = PAPER, ground = -99 }) {
    meshProgram.use();
    gl.disable(gl.BLEND);
    gl.depthMask(true);
    meshProgram.set({
      ...cast,
      model: mat.place(at, turn, size),
      post: shape === post ? 1 : 0,
      rough,
      metal,
      ink,
      ground,
      marked: sign ? 1 : 0,
    });
    if (sign) gl.bindTexture(gl.TEXTURE_2D, marks.get(mark(sign)));
    gl.bindVertexArray(shape.vao);
    if (copies) {
      gl.bindBuffer(gl.ARRAY_BUFFER, copyBuffer);
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(copies.flat()), gl.DYNAMIC_DRAW);
      [3, 3, 4].forEach((width, index) => {
        gl.enableVertexAttribArray(3 + index);
        gl.vertexAttribPointer(3 + index, width, gl.FLOAT, false, 40, [0, 12, 24][index]);
        gl.vertexAttribDivisor(3 + index, 1);
      });
      gl.drawElementsInstanced(gl.TRIANGLES, shape.length, gl.UNSIGNED_SHORT, 0, copies.length);
      for (const place of [3, 4, 5]) gl.disableVertexAttribArray(place);
    } else {
      gl.vertexAttrib3f(3, 0, 0, 0);
      gl.vertexAttrib3f(4, 1, 1, 1);
      gl.vertexAttrib4f(5, ...tint, glow);
      gl.drawElements(gl.TRIANGLES, shape.length, gl.UNSIGNED_SHORT, 0);
    }
    gl.bindVertexArray(null);
  }

  function dots(cloud, { at, turn, size, light = 1, grain = 0.052, aperture = 0.05 } = {}) {
    if (!cloud.size) return;
    dotProgram.use();
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE);
    gl.depthMask(false);
    dotProgram.set({ ...cast, model: mat.place(at, turn, size), light, grain, aperture });
    gl.bindVertexArray(dotVao);
    gl.bindBuffer(gl.ARRAY_BUFFER, dotBuffer);
    gl.bufferData(gl.ARRAY_BUFFER, cloud.data.subarray(0, cloud.size * 4), gl.DYNAMIC_DRAW);
    gl.drawArrays(gl.POINTS, 0, cloud.size);
    gl.bindVertexArray(null);
  }

  /* Showing a scene */

  /** Drop every scene for good. A frozen picture beside live prices would mislead. */
  function giveUp(reason) {
    console.warn("The 3D scenes stopped.", reason);
    root.classList.add("flat");
  }
  canvas.addEventListener("webglcontextlost", () => giveUp("The graphics context was lost."));

  const cast = {};
  const over = { x: 0, y: 0, on: false };

  /** Where the mouse is over an element, from -1 to 1 each way. */
  function hover(element, box) {
    const area = element.closest("button, .surface") || element;
    over.on = cursor.live && !clock.isStill() && area.matches(":hover");
    over.x = over.on ? clamp(((cursor.x - box.left) / box.width) * 2 - 1, -1.4, 1.4) : 0;
    over.y = over.on ? clamp(((cursor.y - box.top) / box.height) * 2 - 1, -1.4, 1.4) : 0;
    return over;
  }

  const stand = (scene, aspect, hand, tip) => {
    const aim = scene.aim || [0, 0, 0];
    const [ex, ey, ez] = scene.eye || [0, 1.5, 9.4];
    // A narrow frame steps back so that the subject still fits across it.
    const back = Math.max(1, (scene.wide || 1.7) / aspect);
    const eye = [ex + hand.x * 1.4, ey - hand.y * 0.9 + tip * 2.4, ez].map((value, axis) => aim[axis] + (value - aim[axis]) * back);
    return {
      eye,
      view: mat.look(eye, aim),
      lens: mat.perspective(FOV, aspect, 0.5, 80),
      focus: Math.hypot(eye[0] - aim[0], eye[1] - aim[1], eye[2] - aim[2]),
    };
  };

  function exhibit(sheet, scene, rate = 60) {
    const paper = sheet.getContext("2d");
    const hand = { x: 0, y: 0, warm: 0 };
    clock.add(
      sheet,
      (time, dt) => {
        const box = sheet.getBoundingClientRect();
        if (!fitCanvas(sheet, box.width, box.height, Math.min(window.devicePixelRatio || 1, clock.slow ? 1 : 2))) return;
        const goal = hover(sheet, box);
        hand.x = chase(hand.x, goal.x, 5, dt);
        hand.y = chase(hand.y, goal.y, 5, dt);
        hand.warm = chase(hand.warm, goal.on ? 1 : 0, 5, dt);
        // The view tips as the scene crosses the screen, which gives it depth while you scroll.
        const tip = clock.isStill() ? 0 : clamp((box.top + box.height / 2) / window.innerHeight - 0.5, -0.7, 0.7);

        const { width, height } = sheet;
        if (canvas.width < width) canvas.width = width;
        if (canvas.height < height) canvas.height = height;
        gl.viewport(0, 0, width, height);
        gl.enable(gl.SCISSOR_TEST);
        gl.scissor(0, 0, width, height);
        gl.enable(gl.DEPTH_TEST);
        gl.depthMask(true);
        gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);

        Object.assign(cast, (scene.stand || stand)(scene, width / height, hand, tip), { tall: height });
        try {
          scene.draw(time, dt, hand, width / height);
        } catch (error) {
          giveUp(error);
          return;
        }

        paper.clearRect(0, 0, width, height);
        paper.drawImage(canvas, 0, canvas.height - height, width, height, 0, 0, width, height);
      },
      { still: scene.still, rate },
    );
  }

  /* Parts that several scenes share */

  const random = seeded(7);
  const around = (size) => (random() - 0.5) * 2 * size;

  /** Loose points that fill the space around a subject. */
  function mist(amount, [w, h, d]) {
    const cloud = new Cloud(amount);
    for (let index = 0; index < amount; index += 1) cloud.add(around(w), around(h), around(d), random() ** 2);
    return cloud;
  }

  const air = mist(120, [4.6, 2.4, 3]);
  const drawAir = (t) => dots(air, { light: 0.55, turn: [0, t * 0.05, 0] });

  /** A figure-of-eight around two points on the x axis. */
  const loop = (angle, width, height, depth) => {
    const s = Math.sin(angle);
    const c = Math.cos(angle);
    const fold = 1 + s * s;
    return [(width * c) / fold, (height * s * c) / fold, depth * s];
  };

  const stack = (copies, x, z, base, level, size, glow = 0) => {
    for (let index = 0; index < level; index += 1) {
      const part = Math.min(1, level - index);
      const heat = clamp(index / 7);
      const paint = heat < 0.5 ? mixAll(WINE, RED, heat * 2) : mixAll(RED, EMBER, heat * 2 - 1);
      const wide = size * (0.6 + 0.4 * part);
      copies.push([x, base + index * size * 0.35 + (1 - part) * 0.7, z, wide, wide * 1.15, wide, ...paint, heat * 0.12 + glow]);
    }
  };

  /** Price bins with the active one lit. Paper below the price, red above it. */
  function bins(count, gap) {
    const middle = (count - 1) / 2;
    return (at, base, tall) => {
      const copies = [];
      for (let index = 0; index < count; index += 1) {
        const away = (index - middle) / (count * 0.3);
        const hot = Math.exp(-(((index - at) / 0.8) ** 2));
        const height = tall * (0.2 + 0.7 * Math.exp(-away * away) + 0.07 * Math.sin(index * 2.4)) * (1 + hot * 0.12);
        const paint = index < at ? PAPER : RED;
        const wide = gap * 0.36 * (1 + hot * 0.3);
        copies.push([(index - middle) * gap, base, hot * 0.5, wide, height, wide, ...paint, 0.06 + hot * (index < at ? 0.2 : 0.8)]);
      }
      return copies;
    };
  }

  const beat = (t, length, share) => Math.floor(t / length) + ramp(0, 1, clamp(fract(t / length) / share));

  /* One small object for each product. Each maker returns a scene with its own state. */

  const makers = {
    swaps() {
      const row = bins(15, 0.5);
      let at = 7;
      return {
        still: 1.4,
        eye: [0, 1.9, 9.4],
        draw(t, dt, hand) {
          const goal = mix(7 + Math.sin(t * 0.6) * 4 + Math.sin(t * 1.7) * 0.8, 7 + hand.x * 7, hand.warm);
          at = chase(at, clamp(goal, 0, 14), 6, dt);
          mesh(post, { copies: row(at, -1.6, 3), rough: 0.18 });
          drawAir(t);
        },
      };
    },

    /* Every order in a round turns at once, at one price. */
    batchAuction() {
      return {
        still: 0.4,
        eye: [0, 1.5, 9.4],
        draw(t) {
          const turn = beat(t, 3, 0.35) * Math.PI;
          for (let index = -3; index <= 3; index += 1) {
            const bid = index < 0 || (index === 0 && Math.sin(turn) > 0);
            mesh(coin, { at: [index * 1.12, Math.cos(index * 0.5) * 0.5 - 0.35, 0], turn: [1.45, turn + 0.3, 0], size: 0.6, tint: bid ? RED : NIGHT, mark: "XOR", metal: 0.25 });
          }
          mesh(hoop, { at: [0, 0.1, 0], turn: [Math.PI / 2 - 0.25, 0, 0], size: 1.25 + Math.abs(Math.sin(turn)) * 0.35, tint: EMBER, glow: 0.3 + Math.abs(Math.sin(turn)) * 0.7, metal: 0.6 });
          drawAir(t);
        },
      };
    },

    n3x() {
      const orbit = new Cloud(220);
      for (let index = 0; index < 220; index += 1) {
        const angle = (index / 220) * TAU;
        orbit.add(Math.cos(angle) * 2.75, 0.2, Math.sin(angle) * 1.8, 0.35);
      }
      return {
        still: 2.9,
        eye: [0, 1.9, 9.4],
        draw(t) {
          ["USDT", "USDC", "KUSD"].forEach((mark, index) => {
            const angle = t * 0.45 + (index * TAU) / 3 - 0.6;
            mesh(coin, {
              at: [Math.cos(angle) * 2.75, 0.2 + Math.sin(t * 0.9 + index * 2) * 0.12, Math.sin(angle) * 1.8],
              turn: [1.32, Math.sin(t * 0.55 + index * 2) * 0.5, 0],
              size: 0.76,
              tint: NIGHT,
              mark,
              metal: 0.35,
            });
          });
          mesh(ball, { at: [0, -0.15, 0], turn: [-0.2, Math.sin(t * 0.5) * 0.25, 0], size: 1.4, mark: "n3x", glow: 0.14, rough: 0.12 });
          dots(orbit, { light: 1.3 });
          drawAir(t);
        },
      };
    },

    /* A track without an end. */
    perps() {
      const track = new Cloud(1500);
      return {
        still: 0.9,
        eye: [0, 4.2, 8.2],
        draw(t) {
          track.clear();
          for (let index = 0; index < 1500; index += 1) {
            const angle = (index / 1500) * TAU;
            const lane = 1 + ((index % 5) - 2) * 0.05;
            const lead = fract((t * 1.1 - angle) / TAU);
            // One arm passes over the other where they cross.
            const [x, z, y] = loop(angle, 3.5 * lane, 5.6 * lane, 0.4);
            track.add(x, y, z, 0.24 + Math.exp(-lead * 5) * 0.75);
          }
          const [x, z, y] = loop(t * 1.1, 3.5, 5.6, 0.4);
          mesh(ball, { at: [x, y + 0.36, z], size: 0.36, glow: 0.4, rough: 0.12 });
          dots(track, { light: 1.8, grain: 0.076 });
          drawAir(t);
        },
      };
    },

    farms() {
      return {
        still: 3.5,
        eye: [0, 3.4, 9.4],
        aim: [0, -0.2, 0],
        draw(t, dt, hand) {
          const copies = [];
          for (let row = 0; row < 3; row += 1) {
            for (let column = 0; column < 7; column += 1) {
              const x = (column - 3) * 1.05 + (row % 2) * 0.5 - 0.2;
              const z = (row - 1) * 1.05;
              const near = Math.exp(-((x - hand.x * 3.8) ** 2) * 0.5) * hand.warm;
              stack(copies, x, z, -1.3, clamp(3.6 + Math.sin(x * 0.75 + z - t * 1.1) * 2.6 + near * 4, 0.4, 10), 0.44, near * 0.3);
            }
          }
          mesh(coin, { copies, rough: 0.16, metal: 0.12, mark: "XOR" });
          drawAir(t);
        },
      };
    },

    /* A raise fills up until it lifts through the goal. */
    launchpad() {
      const sea = new Cloud(60 * 24);
      return {
        still: 3.6,
        eye: [0, 1.7, 9.4],
        aim: [0, 0.2, 0],
        draw(t) {
          const now = t % 7;
          const level = ramp(0.2, 3.4, now) * (1 - ramp(6, 6.9, now));
          sea.clear();
          for (let row = 0; row < 24; row += 1) {
            for (let column = 0; column < 60; column += 1) {
              const x = mix(-4.6, 4.6, column / 59);
              const z = mix(2.6, -4, row / 23);
              const far = Math.hypot(x, z);
              const wave = Math.sin(far * 4 - t * 2.6) * 0.08 * Math.exp(-far * 0.35) * (0.4 + level) + Math.sin(x * 1.3 + t) * 0.03;
              sea.add(x, -1.3 + wave, z, 0.16 + 0.66 * Math.exp(-far * 0.5) * level + wave * 2.2);
            }
          }
          const won = level > 0.95 ? 1 : 0;
          mesh(ball, { at: [0, mix(-2.3, 0.7, level), 0], size: 0.95, glow: 0.2 + won * 0.4, rough: 0.14, ground: -1.3 });
          mesh(hoop, { at: [0, 0.7, 0], turn: [Math.sin(t * 0.6) * 0.14, 0, Math.sin(t * 0.45) * 0.1], size: 1.45, tint: won ? EMBER : [0.4, 0.3, 0.3], glow: won * 0.9, metal: 0.8 });
          dots(sea, { light: 1.7, grain: 0.06 });
          drawAir(t);
        },
      };
    },

    /* An option's value: price runs across, time to expiry runs into the page. */
    options() {
      const sheet = new Cloud(80 * 28);
      const value = (x, w) => Math.log1p(Math.exp((x - 0.1) / w)) * w * 0.8 - 0.8;
      let price = 0.6;
      return {
        still: 2.2,
        eye: [2.4, 3, 8.6],
        aim: [0, 0.25, -0.2],
        draw(t, dt, hand) {
          price = chase(price, mix(0.35 + Math.sin(t * 0.55) * 1.9, clamp(hand.x * 3, -2.7, 2.7), hand.warm), 6, dt);
          sheet.clear();
          for (let row = 0; row < 28; row += 1) {
            const depth = row / 27;
            const w = 0.05 + depth * 0.95;
            for (let column = 0; column < 80; column += 1) {
              const x = mix(-3.3, 3.3, column / 79);
              const y = value(x, w) + Math.sin(x * 2 + t * 1.3 + row * 0.5) * 0.03 * depth;
              sheet.add(x, y, mix(1.5, -2.4, depth), clamp(0.24 + (y + 0.8) * 0.2 + Math.exp(-((x - price) ** 2) * 9) * 0.45));
            }
          }
          mesh(ball, { at: [price, value(price, 0.05) + 0.24, 1.5], size: 0.28, glow: 0.35, rough: 0.12 });
          dots(sheet, { light: 1.6, grain: 0.066 });
        },
      };
    },

    /* A dome that stops what falls on it. */
    cover() {
      const dome = new Cloud(1500);
      for (let index = 0; index < 3000; index += 1) {
        const [x, y, z] = onSphere(index);
        if (y > -0.08) dome.add(x, y, z, 0.24 + y * 0.35 + random() * 0.15);
      }
      const rain = Array.from({ length: 70 }, () => [around(3), around(1.4), random(), 0.35 + random() * 0.4]);
      const drops = new Cloud(70 * 7);
      return {
        still: 1.2,
        eye: [0, 1.6, 9.4],
        aim: [0, 0.35, 0],
        draw(t) {
          drops.clear();
          for (const [x, z, start, speed] of rain) {
            const reach = Math.hypot(x, z);
            const floor = reach < 1.98 ? Math.sqrt(1.98 ** 2 - reach ** 2) - 1.1 : -1.1;
            const y = mix(3.4, floor, fract(start + t * speed));
            for (let index = 0; index < 7; index += 1) drops.add(x, y + index * 0.07, z, 0.9 - index * 0.11);
          }
          mesh(ball, { at: [0, -0.55, 0], size: 0.6, glow: 0.3, rough: 0.12 });
          dots(dome, { at: [0, -1.1, 0], turn: [0, t * 0.15, 0], size: 1.95, light: 1.4, grain: 0.056 });
          dots(drops, { light: 1.1 });
        },
      };
    },

    /* Offers stream in from every side and settle on one coin. */
    intents() {
      const flow = new Cloud(6 * 90);
      const homes = [[-3.8, 1.5, -1], [-3.6, -1.2, 1], [3.8, 1.3, -0.6], [3.5, -1.3, 0.8], [-1.6, 2.1, -2], [1.9, -1.9, 1.4]];
      return {
        still: 1.6,
        draw(t) {
          flow.clear();
          homes.forEach(([hx, hy, hz], home) => {
            mesh(ball, { at: [hx, hy, hz], size: 0.17, tint: home % 2 ? PAPER : EMBER, glow: 0.2 });
            for (let index = 0; index < 90; index += 1) {
              const u = fract(index / 90 + t * 0.16);
              const bend = Math.sin(u * Math.PI) * (home % 2 ? 0.7 : -0.7);
              const pulse = Math.exp(-((fract(u - t * 0.45 + home * 0.17) - 0.5) ** 2) * 60);
              flow.add(hx * (1 - u) - hy * bend * 0.25, hy * (1 - u) + bend * 0.5, hz * (1 - u), 0.22 + pulse * 0.75);
            }
          });
          mesh(coin, { turn: [1.35, Math.sin(t * 0.8) * 0.6, 0], size: 0.92, mark: "XOR", metal: 0.2, glow: 0.12 });
          dots(flow, { light: 1.7, grain: 0.06 });
          drawAir(t);
        },
      };
    },

    /* Rings that turn inside each other around what they keep. */
    vaults() {
      return {
        still: 1.1,
        draw(t) {
          [2.05, 1.65, 1.27].forEach((size, index) => {
            const way = index % 2 ? -1 : 1;
            mesh(hoop, { turn: [t * 0.5 * way + index, t * 0.32 * way + index * 1.3, 0], size, tint: [RED, PAPER, EMBER][index], metal: 0.75, rough: 0.22, glow: 0.06 });
          });
          mesh(coin, { turn: [1.4, Math.sin(t * 0.8) * 0.7, 0], size: 0.72, mark: "XOR", metal: 0.2, glow: 0.15 });
          drawAir(t);
        },
      };
    },

    /* A coin held in a cage until the condition is met. */
    escrow() {
      const cage = new Cloud(1300);
      for (let edge = 0; edge < 12; edge += 1) {
        const axis = edge % 3;
        const corner = Math.floor(edge / 3);
        for (let index = 0; index < 60; index += 1) {
          const spot = [];
          spot[axis] = mix(-1, 1, index / 59);
          spot[(axis + 1) % 3] = corner % 2 ? 1 : -1;
          spot[(axis + 2) % 3] = corner > 1 ? 1 : -1;
          cage.add(...spot, 0.8);
        }
      }
      for (let index = 0; index < 560; index += 1) {
        const spot = [around(1), around(1), around(1)];
        spot[index % 3] = Math.sign(spot[index % 3]);
        cage.add(...spot, 0.22);
      }
      return {
        still: 0.8,
        draw(t) {
          mesh(coin, { turn: [1.35, Math.sin(t * 0.7) * 0.7, 0], size: 0.86, mark: "XOR", metal: 0.2, glow: 0.12 });
          dots(cage, { turn: [0.45, t * 0.3 + 0.4, 0], size: 1.36, light: 1.8, grain: 0.072 });
          drawAir(t);
        },
      };
    },

    /* A net of services. Checks run along the lines. */
    operators() {
      const nodes = [[0, 0.1, 0.4], [-2.6, 1, -0.6], [-2.1, -1.2, 0.8], [2.5, 1.2, 0.3], [2.3, -1.1, -0.8], [0.3, 1.8, -1.4], [-0.5, -1.7, -1]];
      const lines = [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [1, 5], [3, 5], [2, 6], [4, 6], [1, 2], [3, 4]];
      const wires = new Cloud(lines.length * 46);
      return {
        still: 1.7,
        draw(t) {
          const turn = [0, Math.sin(t * 0.3) * 0.5, 0];
          wires.clear();
          lines.forEach(([from, to], line) => {
            for (let index = 0; index < 46; index += 1) {
              const u = index / 45;
              const pulse = Math.exp(-((fract(t * 0.4 + line * 0.37) - u) ** 2) * 120);
              wires.add(...mixAll(nodes[from], nodes[to], u), 0.2 + pulse * 0.8);
            }
          });
          const copies = nodes.map(([x, y, z], index) => {
            const size = index ? 0.26 : 0.52;
            return [x, y, z, size, size, size, ...(index % 2 ? PAPER : RED), 0.15 + 0.5 * Math.max(0, Math.sin(t * 1.6 + index * 1.9)) ** 6];
          });
          mesh(ball, { copies, turn, rough: 0.16 });
          dots(wires, { turn, light: 1.5, grain: 0.056 });
          drawAir(t);
        },
      };
    },

    /* Collateral on one side, exposure on the other. */
    margin() {
      let tilt = 0;
      return {
        still: 1,
        eye: [0, 1.3, 9.4],
        draw(t, dt, hand) {
          tilt = chase(tilt, mix(Math.sin(t * 0.8) * 0.2 + Math.sin(t * 1.9) * 0.05, hand.x * -0.3, hand.warm), 5, dt);
          const [c, s] = [Math.cos(tilt), Math.sin(tilt)];
          const spot = (x, y) => [x * c - y * s, x * s + y * c - 0.35, 0];
          mesh(post, { copies: [[0, 0, 0, 0.09, 5.4, 0.09, ...PAPER, 0.05]], at: spot(2.7, 0), turn: [0, 0, tilt + Math.PI / 2], rough: 0.2, metal: 0.4 });
          mesh(ball, { at: spot(-2.35, 0.82), size: 0.74, glow: 0.12, rough: 0.12 });
          for (let index = 0; index < 4; index += 1) {
            mesh(coin, { at: spot(2.35, 0.22 + index * 0.23), turn: [0, 0, tilt], size: 0.72, tint: NIGHT, mark: "USDT", metal: 0.35 });
          }
          mesh(ball, { at: [0, -0.88, 0], size: 0.44, tint: EMBER, rough: 0.2 });
          drawAir(t);
        },
      };
    },

    /* A city of points. */
    rwa() {
      const blocks = [[-2.5, 1.5, -0.4, 0.5], [-1.4, 2.6, 0.3, 0.46], [-0.2, 3.4, -0.5, 0.56], [1.1, 2.1, 0.5, 0.5], [2.3, 2.9, -0.3, 0.48]];
      const city = new Cloud(4600);
      for (const [x, tall, z, half] of blocks) {
        const amount = Math.round(tall * 330);
        for (let index = 0; index < amount; index += 1) {
          const face = index % 4;
          const wide = Math.round(around(5)) / 5;
          const side = face < 2 ? [wide, face ? 1 : -1] : [face === 2 ? 1 : -1, wide];
          const level = Math.round(random() * tall * 7) / 7;
          city.add(x + side[0] * half, -1.7 + level, z + side[1] * half, random() < 0.12 ? 0.95 : 0.22 + (level / tall) * 0.36);
        }
      }
      return {
        still: 0.6,
        eye: [0, 2.2, 9.4],
        draw(t, dt, hand) {
          dots(city, { turn: [0, Math.sin(t * 0.28) * 0.45 + hand.x * 0.4, 0], light: 1.6, grain: 0.06 });
          drawAir(t);
        },
      };
    },

    /* Hooks catch the price as it passes. */
    dlmmHooks() {
      const row = bins(13, 0.56);
      return {
        still: 1.2,
        eye: [0, 2.1, 9.4],
        draw(t) {
          const at = 6 + Math.sin(t * 0.7) * 4.4;
          mesh(post, { copies: row(at, -1.7, 2.6), rough: 0.18 });
          for (const spot of [3, 9]) {
            const near = Math.exp(-(((at - spot) / 0.8) ** 2));
            mesh(hoop, { at: [(spot - 6) * 0.56, 0.9 - near * 0.7, 0.2], turn: [0.25, 0, 0], size: 0.72, tint: near > 0.4 ? EMBER : PAPER, metal: 0.6, glow: 0.08 + near * 0.9 });
          }
          drawAir(t);
        },
      };
    },
  };

  /* The pair on show. A fill or a price move sends the coins round faster. */

  const pair = { base: "XOR", quote: "", age: 9 };

  const pairScene = () => {
    const stream = new Cloud(1500);
    const seeds = Array.from({ length: 1500 }, () => [around(0.24), around(0.24), around(0.24)]);
    return {
      still: 1,
      eye: [0, 1.1, 9.4],
      wide: 1.5,
      draw(t, dt) {
        // At rest they sway side by side, so neither hides the other. News takes them round once.
        pair.age += Math.min(dt, 0.05);
        const round = 1 - (1 - clamp(pair.age / 2.2)) ** 3;
        const heat = 1 - round;
        const angle = Math.sin(t * 0.45) * 0.36 + 0.14 + round * TAU;
        const swing = Math.sin(angle);
        const front = Math.cos(angle);
        const turn = (way) => [1.3 + Math.sin(t * 0.7 + way) * 0.12, way * swing * 0.5 + Math.sin(t * 0.5 + way) * 0.25, 0];
        mesh(coin, { at: [-1.5 * front, 0.42 * front, 1.5 * swing], turn: turn(1), size: 1.3, mark: pair.base, metal: 0.2, glow: 0.08 + heat * 0.2 });
        mesh(coin, { at: [1.5 * front, -0.42 * front, -1.5 * swing], turn: turn(-1), size: 1.3, tint: NIGHT, mark: pair.quote, metal: 0.4, rough: 0.16 });
        stream.clear();
        seeds.forEach(([sx, sy, sz], index) => {
          const u = (index / seeds.length) * TAU + t * 0.5 + round * 3;
          const [x, y, z] = loop(u, 3.35, 2.6, 1.9);
          stream.add(x + sx, y + sy, z + sz, 0.3 + 0.35 * Math.sin(u * 3 - t * 2) + heat * 0.3);
        });
        dots(stream, { light: 1.25, grain: 0.05 });
      },
    };
  };

  /*
   * Depth behind the price chart. The front plane matches the drawn chart pixel
   * for pixel and never moves, so prices stay readable: only what lies behind it
   * shifts when the eye does, as it would behind a window.
   */

  const chart = { view: null, focus: null };

  const chartScene = () => {
    const COLUMNS = 116;
    const ROWS = 30;
    const FAR = 3.2;
    const field = new Cloud(COLUMNS * ROWS + 90 * 18);
    const heights = new Float32Array(COLUMNS);
    const drip = Array.from({ length: 90 * 18 }, () => [random(), random()]);
    let grown = 0;

    /** The drawn line's height at x. Past its ends it slopes down to the floor. */
    const lineAt = ({ line, floor }, x) => {
      if (!line.length) return floor;
      const last = line.length - 1;
      if (x <= line[0].x) return mix(line[0].y, floor, ramp(0, 160, line[0].x - x));
      if (x >= line[last].x) return mix(line[last].y, floor, ramp(0, 160, x - line[last].x));
      const next = line.findIndex((spot) => spot.x >= x);
      const [a, b] = [line[next - 1], line[next]];
      return mix(a.y, b.y, (x - a.x) / (b.x - a.x || 1));
    };

    return {
      still: 3,
      stand(scene, aspect, hand, tip) {
        const eye = [hand.x * 0.55, 0.62 - hand.y * 0.3 + tip * 0.5, FAR];
        return {
          eye,
          view: mat.look(eye, [eye[0], eye[1], 0]),
          lens: mat.perspective(2 * Math.atan(1 / FAR), aspect, 0.4, 60, [eye[0] / aspect, eye[1]]),
          focus: FAR,
        };
      },
      draw(t, dt, hand, aspect) {
        const { view } = chart;
        field.clear();
        grown = view ? chase(grown, 1, 2.2, dt) : 0;
        const toX = (x) => (x / view.width - 0.5) * 2 * aspect;
        const toY = (y) => 1 - (y / view.height) * 2;
        const floor = view ? toY(view.floor) : -0.86;
        const lit = chart.focus;

        for (let column = 0; column < COLUMNS; column += 1) {
          const part = column / (COLUMNS - 1);
          const x = mix(-aspect * 1.25, aspect * 1.25, part);
          const goal = view ? toY(lineAt(view, (x / aspect / 2 + 0.5) * view.width)) - floor : 0;
          heights[column] = chase(heights[column], goal, 5, dt);
          const near = lit === null || !view ? 0 : Math.exp(-(((x - toX(lit)) / 0.09) ** 2));
          for (let row = 0; row < ROWS; row += 1) {
            const depth = row / (ROWS - 1);
            const wave = Math.sin(x * 3.1 + row * 0.55 + t * 0.8) * 0.045 + Math.sin(x * 7.3 - row * 0.8 - t * 1.1) * 0.025;
            const ridge = heights[column] * grown * (1 - depth * 0.8) * (0.86 + 0.14 * Math.sin(row * 1.7 + x * 2));
            field.add(x, floor + ridge + wave * (0.4 + depth), -0.12 - depth * 5.5, clamp(0.1 + ridge * 0.42 + near * 0.6 * (1 - depth) + wave));
          }
        }

        if (view?.line.length > 1) {
          const [from, to] = [view.line[0].x, view.line.at(-1).x];
          for (const [across, start] of drip) {
            const x = mix(from, to, across);
            const top = toY(lineAt(view, x)) - floor;
            const fall = fract(start + t * 0.05);
            const near = lit === null ? 0 : Math.exp(-(((x - lit) / 14) ** 2));
            field.add(toX(x), floor + top * grown * (1 - fall), -0.02, (0.12 + 0.34 * (1 - fall) ** 2 + near * 0.5) * grown);
          }
        }
        dots(field, { light: 1.15, grain: 0.024, aperture: 0.012 });
        if (!view) return;

        const unit = 2 / view.height;
        const ranges = view.line.filter(({ low, high }) => low - high > 5);
        if (ranges.length) {
          const wide = 2 * unit;
          mesh(post, { copies: ranges.map(({ x, low, high }) => [toX(x), toY(low), 0, wide, (low - high) * unit * grown, wide, ...PAPER, 0.1]), rough: 0.3 });
        }
        if (view.fills.length) {
          const copies = view.fills.map(({ x, y, side }) => {
            const size = (lit !== null && Math.abs(lit - x) < 1 ? 10 : 7.5) * unit * grown;
            return [toX(x), toY(y), 0, size, size, size, ...(side === "buy" ? BUY : SELL), 0.35];
          });
          mesh(ball, { copies, rough: 0.14 });
        }
      },
    };
  };

  gl.clearColor(0, 0, 0, 0);
  drawToken();

  /* What app.js and motion.js use */

  const shown = new Map();

  return {
    /** A canvas with the product's object. The same one comes back every time, so refreshes do not restart it. */
    emblem(key, place) {
      const name = `${place}:${key}`;
      if (!shown.has(name)) {
        if (!makers[key]) return null;
        const sheet = document.createElement("canvas");
        sheet.className = "emblem";
        sheet.setAttribute("aria-hidden", "true");
        exhibit(sheet, makers[key](), place === "card" ? 45 : 60);
        shown.set(name, sheet);
      }
      clock.refresh();
      return shown.get(name);
    },

    showPair: (sheet) => exhibit(sheet, pairScene()),
    showChart: (sheet) => exhibit(sheet, chartScene()),

    setPair(base, quote) {
      Object.assign(pair, { base, quote });
      clock.refresh();
    },

    /** Pixel positions of what the chart draws, or null when it is empty. */
    setChart(view) {
      chart.view = view;
      chart.focus = null;
      clock.refresh();
    },

    focusChart(x) {
      chart.focus = x;
      clock.refresh();
    },

    spin() {
      pair.age = 0;
    },
  };
})();
