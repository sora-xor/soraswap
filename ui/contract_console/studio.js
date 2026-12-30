/*
 * The 3D renderer. One WebGL context draws every scene, and each finished frame
 * is copied into the 2D canvas that sits in the layout. The scenes are in scenes.js.
 */

const RED = [0.93, 0.13, 0.2];
const EMBER = [1, 0.42, 0.31];
const PAPER = [1, 0.95, 0.92];
const NIGHT = [0.1, 0.03, 0.045];
const WINE = [0.36, 0.04, 0.09];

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

/** Null where WebGL2 or a graphics card is missing. The console then works the same without scenery. */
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

  /** Drop every scene for good. A frozen bridge beside live routes would mislead. */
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

  gl.clearColor(0, 0, 0, 0);
  drawToken();
  return { exhibit, mesh, dots, ball, coin, post, hoop };
})();
