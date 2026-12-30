/*
 * The console's 3D scenes: the bridge lanes at the top, one object for each
 * contract family and one for each panel.
 */

/** Null when there is no 3D. */
const scenes = (() => {
  if (!studio) return null;
  const { exhibit, mesh, dots, ball, coin, post, hoop } = studio;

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

  /* The first part of a contract's key, and the object that stands for it. */
  const FAMILIES = {
    automation: "automation",
    batch_amm: "batchAuction",
    bridge: "bridge",
    cover: "cover",
    dlmm: "swaps",
    dlmm_hooks: "dlmmHooks",
    escrow: "escrow",
    farms: "farms",
    intents: "intents",
    launchpad: "launchpad",
    margin: "margin",
    n3x: "n3x",
    operators: "operators",
    options: "options",
    perps: "perps",
    referral: "referral",
    rwa: "rwa",
    vaults: "vaults",
  };

  /* One small object for each contract family and panel. Each maker returns a scene with its own state. */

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

    /* A suspension bridge of points. One message crosses at a time. */
    bridge() {
      const TOWERS = [-1.75, 1.75];
      const frame = new Cloud(3600);
      const deck = (x) => -0.55 + 0.16 * Math.cos(x * 0.42);
      const cable = (x) => {
        const [low, high] = [deck(x) + 0.16, 1.45];
        if (Math.abs(x) <= 1.75) return mix(low, high, (x / 1.75) ** 2);
        return mix(high, deck(4), clamp((Math.abs(x) - 1.75) / 2.25) ** 0.8);
      };
      for (let index = 0; index < 220; index += 1) {
        const x = mix(-4, 4, index / 219);
        for (let lane = -2; lane <= 2; lane += 1) frame.add(x, deck(x), lane * 0.16, Math.abs(lane) === 2 ? 0.62 : 0.3);
        for (const side of [-0.38, 0.38]) {
          frame.add(x, cable(x), side, 0.72);
          if (index % 7) continue;
          for (let step = 1; step < 14; step += 1) frame.add(x, mix(deck(x), cable(x), step / 14), side, 0.34);
        }
      }
      const sea = new Cloud(56 * 14);
      return {
        still: 1.9,
        eye: [2.2, 1.5, 8.8],
        aim: [0, 0.1, 0],
        draw(t) {
          sea.clear();
          for (let row = 0; row < 14; row += 1) {
            for (let column = 0; column < 56; column += 1) {
              const [x, z] = [mix(-4.4, 4.4, column / 55), mix(1.8, -2.6, row / 13)];
              const wave = Math.sin(x * 1.5 + t * 1.1 + row) * 0.06 + Math.sin(x * 3.4 - t * 1.4 + z * 2) * 0.03;
              sea.add(x, -1.6 + wave, z, 0.16 + wave * 2.4);
            }
          }
          const x = mix(-3.9, 3.9, fract(t * 0.16));
          mesh(post, { copies: TOWERS.flatMap((at) => [-0.38, 0.38].map((side) => [at, -1.5, side, 0.075, 3, 0.075, ...PAPER, 0.08])), rough: 0.25 });
          mesh(ball, { at: [x, deck(x) + 0.22, 0], size: 0.2, tint: EMBER, glow: 0.6 });
          dots(frame, { light: 1.6, grain: 0.056 });
          dots(sea, { light: 1.5, grain: 0.056 });
        },
      };
    },

    /* Blocks linked one after another. The newest glows. */
    chain() {
      const GAP = 1.12;
      return {
        still: 2.6,
        eye: [-1.6, 1.5, 9],
        draw(t) {
          const slide = beat(t, 2.6, 0.4);
          const step = Math.floor(slide);
          for (let index = 0; index < 8; index += 1) {
            const age = index + fract(slide);
            const x = 3.3 - age * GAP;
            const flat = (step - index) % 2 === 0;
            const fresh = Math.exp(-age * 0.9);
            const drop = index ? 0 : (1 - fract(slide)) * 1.5;
            // The oldest link shrinks away before the edge of the picture.
            const kept = ramp(6.2, 4.8, age);
            if (kept < 0.02) continue;
            mesh(hoop, {
              at: [x, drop, 0],
              turn: [flat ? 0.18 : Math.PI / 2 - 0.12, 0, 0],
              size: [0.86 * kept, 1.5 * kept, 0.6 * kept],
              tint: mixAll(index % 3 ? RED : PAPER, EMBER, fresh),
              metal: 0.7,
              rough: 0.2,
              glow: 0.05 + fresh * 0.7,
            });
          }
          drawAir(t);
        },
      };
    },

    /* Many leaves, one root. Checks climb the tree until the root lights up. */
    proof: () => tree(1),

    /* The same tree read from the root: one account brings the next. */
    referral: () => tree(-1),

    /* A request goes out and a response comes back, twisted into one cable. */
    wire() {
      const cable = new Cloud(1500);
      return {
        still: 1.3,
        draw(t) {
          cable.clear();
          for (let index = 0; index < 700; index += 1) {
            const s = index / 700;
            const x = mix(-4.2, 4.2, s);
            const angle = x * 1.7 + t * 0.9;
            const swell = 0.72 + 0.14 * Math.sin(x * 1.1 - t);
            const jitter = ((index * 37) % 11) / 11 - 0.5;
            const out = Math.exp(-((fract(s - t * 0.34) - 0.5) ** 2) * 90);
            const back = Math.exp(-((fract(s + t * 0.34) - 0.5) ** 2) * 90);
            cable.add(x, Math.sin(angle) * swell + jitter * 0.12, Math.cos(angle) * swell, 0.28 + out * 0.4);
            cable.add(x, -Math.sin(angle) * swell + jitter * 0.12, -Math.cos(angle) * swell, 0.4 + back * 0.6);
          }
          dots(cable, { light: 1.7, grain: 0.066 });
          drawAir(t);
        },
      };
    },

    /* A call passes the gates one by one. */
    gate() {
      const trail = new Cloud(60);
      return {
        still: 1.05,
        eye: [2.8, 1.2, 8.6],
        draw(t) {
          const x = mix(-4.4, 4.6, fract(t * 0.24));
          trail.clear();
          for (let index = 0; index < 60; index += 1) trail.add(x - 0.3 - index * 0.045, Math.sin(index * 2.4) * 0.05, Math.cos(index * 2.4) * 0.05, 0.9 - index * 0.013);
          [-1.9, 0, 1.9].forEach((at, index) => {
            const near = Math.exp(-(((x - at) / 0.6) ** 2));
            mesh(hoop, { at: [at, 0, 0], turn: [0, 0, Math.PI / 2 + Math.sin(t * 0.7 + index) * 0.08], size: 1.05 + near * 0.16, tint: near > 0.35 ? EMBER : [RED, PAPER, RED][index], metal: 0.65, glow: 0.05 + near * 0.9 });
          });
          mesh(ball, { at: [x, 0, 0], size: 0.34, glow: 0.4, rough: 0.12 });
          dots(trail, { light: 1.4, grain: 0.07 });
          drawAir(t);
        },
      };
    },

    /* Jobs wait in a ring and run when the hand reaches them. */
    automation() {
      const JOBS = 26;
      return {
        still: 1.6,
        eye: [0, 3.6, 8.4],
        aim: [0, -0.2, 0],
        draw(t) {
          const hand = fract(t * 0.12) * TAU;
          const copies = Array.from({ length: JOBS }, (_, index) => {
            const angle = (index / JOBS) * TAU;
            const since = fract((hand - angle) / TAU);
            const hot = Math.exp(-since * 9);
            return [Math.cos(angle) * 2.7, -0.8, Math.sin(angle) * 2.2, 0.13, 0.55 + hot * 1.3, 0.13, ...(hot > 0.3 ? EMBER : index % 2 ? RED : PAPER), 0.06 + hot * 0.8];
          });
          mesh(post, { copies, rough: 0.18 });
          mesh(coin, { at: [0, -0.35, 0], turn: [0.5, -hand, 0], size: 0.95, mark: "XOR", metal: 0.2, glow: 0.1 });
          drawAir(t);
        },
      };
    },
  };

  /** Eight leaves joined in pairs up to one root. `way` is 1 for up and -1 for down. */
  function tree(way) {
    const rows = [8, 4, 2, 1].map((width, level) =>
      Array.from({ length: width }, (_, index) => [((index + 0.5) / width - 0.5) * 6.6, -1.5 + level * 1.02, Math.sin(index * 2.1 + level) * 0.5 * (3 - level) * 0.6]),
    );
    const wires = new Cloud(14 * 40);
    return {
      still: 2.1,
      eye: [0, 1.1, 9.4],
      aim: [0, 0.1, 0],
      draw(t) {
        const turn = [0, Math.sin(t * 0.35) * 0.4, 0];
        const climb = fract(t * 0.28) * 4.4 - 0.4;
        const heat = (level) => Math.exp(-(((way > 0 ? climb : 3 - climb) - level) ** 2) * 5);
        wires.clear();
        rows.slice(0, -1).forEach((row, level) =>
          row.forEach((from, index) => {
            for (let step = 0; step < 40; step += 1) {
              const u = step / 39;
              wires.add(...mixAll(from, rows[level + 1][index >> 1], u), 0.24 + heat(level + u) * 0.7);
            }
          }),
        );
        const copies = rows.flatMap((row, level) =>
          row.map((spot) => {
            const size = [0.17, 0.22, 0.3, 0.5][level];
            return [...spot, size, size, size, ...(level === 3 ? RED : level % 2 ? EMBER : PAPER), 0.08 + heat(level) * 0.7];
          }),
        );
        mesh(ball, { copies, turn, rough: 0.16 });
        dots(wires, { turn, light: 1.6, grain: 0.06 });
        drawAir(t);
      },
    };
  }

  /*
   * The lanes at the top of the page. Every governed route in the live registry
   * is one bridge from XOR to its network. Traffic is drawn only on a lane whose
   * route is active, so the picture never claims more than the registry does.
   */

  const NETWORKS = { ethereum_mainnet: "ETH", bsc_mainnet: "BSC", ton_mainnet: "TON", ton_testnet: "TON" };
  const lanes = { shown: new Map(), chosen: null, age: 9 };

  const lanesScene = () => {
    const STEPS = 120;
    const field = new Cloud(6 * (STEPS * 6 + 12 * 9) + 1400);
    const loose = Array.from({ length: 1400 }, () => [random() ** 1.7, around(1), around(1), random()]);
    let empty = 1;

    return {
      still: 2,
      eye: [0, 1.7, 9.4],
      wide: 2.3,
      draw(t, dt, hand, aspect) {
        // A wide frame gets longer lanes.
        const reach = clamp(aspect * 0.42, 0.9, 1.4);
        lanes.age += Math.min(dt, 0.05);
        const wave = lanes.age * 0.7;
        const home = [-3.05 * Math.min(reach, 1.1), -0.1 + Math.sin(t * 0.6) * 0.08, 0.5];
        const list = [...lanes.shown.values()];
        const live = list.filter((lane) => lane.goal);
        field.clear();

        for (const lane of list) {
          lane.grown = chase(lane.grown, lane.goal, lane.goal ? 1.8 : 6, dt);
          if (!lane.goal && lane.grown < 0.01) {
            lanes.shown.delete(lane.chain);
            continue;
          }
          const index = Math.max(0, live.indexOf(lane));
          const u = live.length > 1 ? index / (live.length - 1) : 0.45;
          // Every other coin stands further out, so none hides its neighbor.
          const goal = [(index % 2 ? 3.35 : 2.05) * reach, mix(1.5, -1.15, u), mix(-1.5, 1.2, u)];
          lane.at = lane.at ? lane.at.map((value, axis) => chase(value, goal[axis], 4, dt)) : goal;
          lane.warm = chase(lane.warm, lanes.chosen === lane.domain ? 1 : 0, 5, dt);
          const far = [lane.at[0], lane.at[1] + Math.sin(t * 0.7 + index * 2) * 0.07, lane.at[2]];

          const base = 0.2 + lane.active * 0.08 + lane.warm * 0.22;
          const spot = (s) => mixAll(home, far, s);
          const rise = (s) => Math.sin(s * Math.PI) * (0.85 + lane.warm * 0.15);
          const news = (s) => Math.exp(-((s - wave) ** 2) * 50) * 0.7;
          for (let step = 0; step < STEPS; step += 1) {
            const s = mix(0.15, 0.94, step / (STEPS - 1));
            if (s > lane.grown) break;
            const [x, y, z] = spot(s);
            const heat = news(s);
            const lift = y - Math.sin(s * Math.PI) * 0.12;
            for (let strand = -1.5; strand <= 1.5; strand += 1) field.add(x, lift, z + strand * 0.11, base + heat);
            for (const side of [-0.17, 0.17]) field.add(x, lift + rise(s), z + side, base + 0.2 + heat);
            if (step % 10 || step === 0) continue;
            for (let knot = 1; knot < 9; knot += 1) field.add(x, lift + rise(s) * (knot / 9), z, base * 0.8);
          }

          if (lane.active) {
            const copies = [];
            for (let message = 0; message < 4; message += 1) {
              const out = message % 2 === 0;
              const u2 = fract(t * 0.13 + message * 0.25 + index * 0.17);
              const s = mix(0.17, 0.92, out ? u2 : 1 - u2);
              if (s > lane.grown) continue;
              const [x, y, z] = spot(s);
              const size = 0.07 * Math.min(1, u2 * 8, (1 - u2) * 8) * (1 + lane.warm * 0.5);
              copies.push([x, y - Math.sin(s * Math.PI) * 0.12 + 0.09, z + (out ? 0.12 : -0.12), size, size, size, ...(out ? EMBER : PAPER), 0.9]);
            }
            if (copies.length) mesh(ball, { copies });
          }
          mesh(coin, {
            at: far,
            turn: [1.36, Math.sin(t * 0.6 + index * 1.7) * 0.3, 0],
            size: (0.56 + lane.warm * 0.12) * ramp(0.5, 1, lane.grown),
            tint: lane.chain.endsWith("testnet") ? WINE : NIGHT,
            mark: lane.mark,
            metal: 0.35,
            glow: lane.warm * 0.25,
          });
        }

        // Without a registry there is no far side to draw. One lane leaves and fades out.
        empty = chase(empty, live.length ? 0 : 1, 3, dt);
        if (empty > 0.02) {
          for (const [s, a, b, seed] of loose) {
            const u = fract(s + t * 0.02 * (0.4 + seed));
            const spread = 0.12 + u * u * 1.5;
            field.add(mix(home[0] + 1, 4.4, u), home[1] + Math.sin(u * 2.4) * 0.5 + a * spread, home[2] - u * 1.6 + b * spread, 0.5 * (1 - u) * empty);
          }
        }
        const heat = Math.exp(-lanes.age * 1.6);
        mesh(coin, { at: home, turn: [1.34 + Math.sin(t * 0.5) * 0.08, 0.32 + Math.sin(t * 0.45) * 0.2 + (1 - Math.exp(-lanes.age * 2.4)) * TAU, 0], size: 1.12, mark: "XOR", metal: 0.2, glow: 0.1 + heat * 0.4 });
        dots(field, { light: 1.5, grain: 0.048 });
      },
    };
  };

  /* What motion.js uses */

  const shown = new Map();

  return {
    /** Draw a maker's scene into a canvas in the page. */
    show: (name, sheet) => exhibit(sheet, makers[name](), 45),
    showLanes: (sheet) => exhibit(sheet, lanesScene()),

    /** A canvas with a contract family's object. The same one comes back every time, so it does not restart. */
    emblem(family) {
      const name = FAMILIES[family] || "gate";
      if (!shown.has(name)) {
        const sheet = document.createElement("canvas");
        sheet.className = "emblem";
        sheet.setAttribute("aria-hidden", "true");
        exhibit(sheet, makers[name]());
        shown.set(name, sheet);
      }
      clock.refresh();
      return shown.get(name);
    },

    /** `list` holds chain, domain and active for each governed route. `chosen` is the domain being worked on. */
    setLanes(list, chosen) {
      for (const lane of lanes.shown.values()) lane.goal = 0;
      for (const { chain, domain, active } of list) {
        const lane = lanes.shown.get(chain) || { chain, mark: NETWORKS[chain] || chain, grown: 0, warm: 0 };
        lanes.shown.set(chain, Object.assign(lane, { domain, active: active ? 1 : 0, goal: 1 }));
      }
      lanes.chosen = chosen;
      clock.refresh();
    },

    wave() {
      lanes.age = 0;
    },
  };
})();
