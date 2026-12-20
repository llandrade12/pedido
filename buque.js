// Buquê de tulipas feito de letrinhas, desenhado ao vivo num <canvas>.
// Versão em JavaScript do script Python/pygame de diamondart.dev.
// Uso: const b = new Buque(canvas, canvasDaLuz); await b.preparar(); b.tocar();
(() => {
  const TAU = Math.PI * 2, { sin, cos, abs, min, max, hypot, floor, round, exp, PI } = Math;
  const INTRO = 4.6, LOOP = 11;                       // segundos
  const DIST = 17, VIEW = 5.7, MEIO = -0.55, GIRO = 23 * PI / 180, TILT = 20 * PI / 180;
  const [TULIP, STEM, LEAF, BLOSSOM, PAPER, RIBBON, PETAL] = [1, 2, 3, 4, 5, 6, 7];
  const TEMPOS = { [PAPER]: [0, .42], [TULIP]: [.14, .88], [LEAF]: [.14, .88], [BLOSSOM]: [.26, .92], [RIBBON]: [.62, .97] };
  const VOO = .52, BLOOM = [.52, 1];
  const TULIPAS = [[.05, -1.05], [-1, -.85], [.98, -.72], [-1.6, -.15], [1.55, -.15], [-.52, -.2],
    [.55, -.15], [-1.12, .62], [1.08, .66], [.08, .62], [-.45, 1.25], [.62, 1.3]];
  const FOLHAS = 20, RAMOS = 40, FLORZINHAS = 11, ALT = 1.24, LARG = 1.16;
  const PETALAS = 190, CAINDO = 34, VOO_P = .52;
  const KNOT_Y = -2.3;
  const TOKENS = [[' ', ' ', ' '], ['(;)', 'tulip()', 'tulip{}bloom()'], ['|;', 'stem|', 'stem()'], [';,', 'leaf;', 'leaf()'],
    ['*', '*o', '@*'], [':;', 'wrap=', 'paper[]='], ['=-', 'bow()', 'ribbon[]'], ['~', 'petal', 'petal']];
  const ROSA = [246, 112, 146], FUNDO = [206, 30, 86], PALIDO = [255, 230, 226], BASE = [244, 226, 170];

  const clip = (x, a, b) => x < a ? a : x > b ? b : x;
  const ss = (lo, hi, x) => { x = clip((x - lo) / (hi - lo), 0, 1); return x * x * (3 - 2 * x); };
  const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
  const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
  const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const mul = (a, k) => [a[0] * k, a[1] * k, a[2] * k];
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const unit = a => mul(a, 1 / max(hypot(...a), 1e-9));
  const LUZ = unit([-.62, .55, .56]);
  const domo = (x, z) => 1.55 - .24 * x * x - .62 * z;

  function sorteio(seed) {
    const r = () => {
      seed = seed + 0x6D2B79F5 | 0;
      let t = Math.imul(seed ^ seed >>> 15, 1 | seed);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
    const u = (a = 0, b = 1) => a + (b - a) * r();
    const n = (s = 1) => s * Math.sqrt(-2 * Math.log(1 - r())) * cos(TAU * r());
    return { u, n, v3: () => [n(), n(), n()], esfera: q => Array.from({ length: q }, () => unit([n(), n(), n()])) };
  }
  const bezier = (p, n) => Array.from({ length: n }, (_, i) => {
    const t = i / (n - 1), m = 1 - t, w = [m ** 3, 3 * t * m * m, 3 * t * t * m, t ** 3];
    return [0, 1, 2].map(k => w[0] * p[0][k] + w[1] * p[1][k] + w[2] * p[2][k] + w[3] * p[3][k]);
  });
  const resample = (path, n) => Array.from({ length: n }, (_, i) => {
    const f = i / (n - 1) * (path.length - 1), k = min(floor(f), path.length - 2);
    return mix(path[k], path[k + 1], f - k);
  });
  const comprimento = p => p.slice(1).reduce((s, a, i) => s + hypot(...sub(a, p[i])), 0);
  const tangente = (c, i) => unit(sub(c[min(i + 1, c.length - 1)], c[max(i - 1, 0)]));

  /* ---------- geometria: cada ponto ocupa PASSO números ---------- */
  const PASSO = 17; // base 0-2, abertura 3-5, normal 6-8, normal aberta 9-11, cor 12-14, chegada 15, curva 16

  class Flores {
    constructor(sp) {
      this.sp = sp; this.n = 0; this.cap = 1 << 18;
      this.d = new Float32Array(this.cap * PASSO); this.mat = new Uint8Array(this.cap); this.item = new Uint8Array(this.cap);
      this.kind = []; this.delay = []; this.head = [];
      this.r = sorteio(7); this.g = sorteio(9);
      this.papel(); this.laco();
      TULIPAS.forEach(([x, z], k) => this.tulipa(k, [x, domo(x, z), z]));
      for (let k = 0; k < FOLHAS; k++) this.folha(k);
      for (let k = 0; k < RAMOS; k++) this.ramo(k);
      this.fase = this.kind.map(() => this.r.u(0, TAU));
    }
    novo(kind, delay = 0, end = [0, 1, 0]) { this.kind.push(kind); this.delay.push(delay); this.head.push(unit(end)); }
    ponto(off, loc, abre, nrm, nrmA, cor, mat, chega = 0) {
      if (this.n === this.cap) {
        this.cap *= 2;
        const cresce = (T, a, k) => { const b = new T(this.cap * k); b.set(a); return b; };
        this.d = cresce(Float32Array, this.d, PASSO); this.mat = cresce(Uint8Array, this.mat, 1); this.item = cresce(Uint8Array, this.item, 1);
      }
      const d = this.d, o = this.n * PASSO;
      for (let k = 0; k < 3; k++) {
        d[o + k] = off[k] + loc[k]; d[o + 3 + k] = abre ? abre[k] - loc[k] : 0;
        d[o + 6 + k] = nrm[k]; d[o + 9 + k] = nrmA[k]; d[o + 12 + k] = cor[k];
      }
      d[o + 15] = chega;
      d[o + 16] = mat <= BLOSSOM ? clip(off[1] / 4, 0, 1.3) ** 2 : 0;
      this.mat[this.n] = mat; this.item[this.n++] = this.kind.length - 1;
    }
    normais(g, ns, nu) {
      return g.map((_, q) => {
        const i = floor(q / nu), j = q % nu;
        const a = sub(g[min(i + 1, ns - 1) * nu + j], g[max(i - 1, 0) * nu + j]);
        const b = sub(g[i * nu + min(j + 1, nu - 1)], g[i * nu + max(j - 1, 0)]);
        return unit(cross(a, b));
      });
    }
    // f(i, j) devolve {p, a (aberto), c (cor), t (chegada), fora}
    folhaDe(ns, nu, mat, off, f) {
      const q = [];
      for (let i = 0; i < ns; i++) for (let j = 0; j < nu; j++) q.push(f(i, j));
      const n = this.normais(q.map(e => e.p), ns, nu), m = q[0].a ? this.normais(q.map(e => e.a), ns, nu) : n;
      q.forEach((e, k) => {
        if (e.fora) return;
        if (off) this.ponto(off, e.p, e.a, n[k], m[k], e.c, mat, e.t);
        else this.ponto(e.p, [0, 0, 0], null, n[k], n[k], e.c, mat, e.t);
      });
    }
    tubo(path, raios, mat, corDe, off) {
      const n = max(3, floor(comprimento(path) / this.sp)), c = resample(path, n);
      const m = max(6, floor(TAU * max(...raios) / this.sp));
      for (let i = 0; i < n; i++) {
        const t = i / (n - 1), f = t * (raios.length - 1), k = min(floor(f), max(raios.length - 2, 0));
        const r = raios.length > 1 ? raios[k] + (raios[k + 1] - raios[k]) * (f - k) : raios[0];
        const tg = tangente(c, i), s = unit(cross(tg, [.31, .22, .92])), up = cross(s, tg);
        for (let j = 0; j < m; j++) {
          const a = TAU * j / m, nr = add(mul(s, cos(a)), mul(up, sin(a))), p = add(c[i], mul(nr, r));
          if (off) this.ponto(off, p, null, nr, nr, corDe(t), mat); else this.ponto(p, [0, 0, 0], null, nr, nr, corDe(t), mat);
        }
      }
    }
    papel() {
      const L = [250, 228, 196], D = [150, 108, 76], sp = this.sp;
      this.novo(PAPER);
      [[5, .5], [7, .1]].forEach(([cantos, giro], camada) => {
        const nu = floor(TAU * 2.6 / sp), ns = floor(5.8 / sp);
        this.folhaDe(ns, nu, PAPER, null, (i, j) => {
          const a = -PI + TAU * j / nu, s = i / (ns - 1), lado = abs(a) / PI;
          const cunha = abs(((((a / TAU * cantos + giro) % 1) + 1) % 1) * 2 - 1);
          const lim = .35 + .5 * ss(0, .55, lado) + .1 * ss(.5, 1, lado);
          const q = s * (lim + .12 * cunha * ss(.05, .3, lado) - .05 * camada);
          const dobra = sin(a * 9 + 1.4 * camada) + .5 * sin(a * 16 + 2);
          const aba = ss(.8, 1, s) * (1 - ss(.35, .75, lado));
          let r = .3 + 2.35 * q ** .8 + .1 * camada * ss(.1, .5, q) + .14 * aba;
          r += .055 * dobra * ss(0, .2, q) * (1 - .6 * q);
          const tom = .66 + .16 * dobra * (1 - .6 * q) + .1 * s - .35 * exp(-((q / .07) ** 2));
          return { p: [r * sin(a), 5 * q - .16 * aba * aba, r * cos(a)], t: .15 + .85 * q,
            c: mix(mix(D, L, clip(tom, 0, 1)), [255, 244, 216], .8 * ss(.975, .99, s)), fora: camada === 1 && lado > .62 && s < .8 };
        });
      });
      const nu = floor(TAU * 1.4 / sp), ns = floor(2.5 / sp);
      this.folhaDe(ns, nu, PAPER, null, (i, j) => {
        const a = TAU * j / nu, s = i / (ns - 1), dobra = sin(a * 7) + .5 * sin(a * 12 + 1);
        const r = (.3 + .72 * sin(PI / 2 * s ** .8)) * (1 + .1 * dobra * (1 - .4 * s));
        return { p: [r * sin(a), -1.75 * s + .05 * dobra * s, r * cos(a)], t: .45 * s,
          c: mix(D, L, clip(.55 + .26 * dobra + .15 * s, 0, 1)), fora: cos(a) <= -.55 };
      });
    }
    laco() {
      const L = [255, 176, 180], D = [176, 78, 92], sp = this.sp, O = [0, 0, 0];
      this.novo(RIBBON);
      const nu = floor(TAU * .5 / sp), ns = max(6, floor(.3 / sp));
      this.folhaDe(ns, nu, RIBBON, O, (i, j) => {
        const a = TAU * j / nu, h = -1 + 2 * i / (ns - 1);
        return { p: [.4 * sin(a), .13 * h, .4 * cos(a)], c: mix(D, L, .6 + .3 * cos(h * 7)), t: .3 * abs((((a - PI) + TAU) % TAU) / PI - 1) };
      });
      const frente = [0, .02, .46];
      for (const l of [-1, 1]) {
        const alca = bezier([O, [l * 1.25, .95, .2], [l * 1.75, -.7, .34], [0, 0, .1]], 80);
        const ponta = bezier([[0, 0, .05], [l * .35, -.5, .42], [l * .5, -1.15, .75], [l * 1.05, -2.05, .8]], 60);
        for (const [path, w0] of [[alca, .14], [ponta, .15]]) {
          const n = floor(comprimento(path) / sp * 1.2), c = resample(path, n), nv = max(7, floor(2 * w0 / sp * 1.2));
          const lado = c.map((_, i) => unit(add(mul(unit(cross(tangente(c, i), [0, 0, 1])), .8), [0, 0, .5])));
          this.folhaDe(n, nv, RIBBON, O, (i, j) => {
            const t = i / (n - 1), v = -1 + 2 * j / (nv - 1), w = w0 * (.35 + .65 * ss(0, .2, t));
            return { p: add(add(frente, c[i]), mul(lado[i], w * v)), t: .32 + .68 * t,
              c: mix(D, L, clip(.55 + .35 * sin(9 * t + l) + .25 * v ** 4, 0, 1)) };
          });
        }
      }
      for (const b of this.g.esfera(700)) this.ponto(O, [b[0] * .15, .02 + b[1] * .14, .54 + b[2] * .1], null, b, b, L, RIBBON, .28);
    }
    caule(fim, raio, cor) {
      const e = [fim[0], fim[1] - KNOT_Y, fim[2]];
      const p = bezier([[0, 0, 0], [e[0] * .15, e[1] * .35, e[2] * .15], [e[0] * .75, e[1] * .68, e[2] * .75], e], 40);
      this.tubo(p, [raio], STEM, () => cor);
      return p;
    }
    tulipa(k, base) {
      const { r, sp } = this;
      this.novo(TULIP, k / (TULIPAS.length - 1), [base[0], base[1] - KNOT_Y, base[2]]);
      const tam = r.u(.88, 1.1), forte = r.u(0, .55), solta = r.u(.35, 1);
      const path = this.caule(base, .055, [112, 150, 70]), topo = path[39];
      const eixo = unit(add(add(unit(sub(topo, path[34])), [r.u(-.2, .2), r.u(-.2, .2), r.u(-.2, .2)]), [0, 0, .12]));
      const lado = unit(cross(abs(eixo[1]) > .9 ? [0, 0, 1] : [0, 1, 0], eixo)), outro = cross(lado, eixo), g = r.u(0, TAU);
      const X = add(mul(lado, cos(g)), mul(outro, sin(g))), Z = sub(mul(outro, cos(g)), mul(lado, sin(g)));
      const monta = (x, y, z) => [0, 1, 2].map(q => (x * X[q] + y * eixo[q] + z * Z[q]) * tam);
      const nos = [0, .14, .42, .75, 1], fech = [.04, .25, .35, .27, .08];
      const aber = [.04, .29, .43, .41, .35].map((v, i) => fech[i] + solta * (v - fech[i]));
      const curva = (ys, s) => ys.reduce((t, y, i) => t + y * nos.reduce((m, n, j) => j === i ? m : m * (s - n) / (nos[i] - n), 1), 0);
      const ns = floor(1.25 * ALT / sp), nu = floor(1.15 / sp);
      for (let pt = 0; pt < 6; pt++) {
        const fora = pt % 2 === 0, giro = r.u(-.1, .1), alto = r.u(.93, 1.06), inclina = r.u(-.03, .05), onda = r.u(0, TAU);
        const gotas = fora ? [0, 1, 2].map(() => [r.u(.25, .85), r.u(-.7, .7), r.u(.026, .04)]) : [];
        this.folhaDe(ns, nu, TULIP, topo, (i, j) => {
          const s = i / (ns - 1), u = -1 + 2 * j / (nu - 1), au = abs(u);
          const contorno = sin(PI * (.15 + .62 * s)) ** .65 * (1 - s ** 6) ** .55;
          const ang = TAU * pt / 6 + giro + 62 * PI / 180 * contorno * u;
          const [p, a] = [[fech, 0], [aber, solta]].map(([perfil, fl]) => {
            let q = curva(perfil, s) * LARG * ((fora ? 1.07 : .9) + .06 * u - .07 * u * u);
            q += inclina * fl * s * s + .02 * exp(-((u / .1) ** 2)) * sin(PI * s) + .01 * cos(u * 11) * sin(PI * s);
            q += (.012 * sin(5 * u + onda) * au + .05 * fl * (1 - u * u)) * s ** 5;
            return monta(q * cos(ang), ALT * alto * s * (fora ? 1 : 1.04) - .035 * fl * s ** 6, q * sin(ang));
          });
          const borda = .7 + .07 * sin(17 * s + onda) + .05 * sin(31 * s + 2 * onda * Math.sign(u)) - .3 * ss(.55, 1, s);
          const chama = ss(borda + .2, borda - .22, au);
          let c = mix(PALIDO, ROSA, chama * (.55 + .45 * ss(1, .6, s)));
          c = mix(c, FUNDO, clip(.72 * exp(-((u / (.48 - .22 * s)) ** 2)) * ss(.98, .4, s) + forte * .45 * chama, 0, 1));
          c = mix(c, FUNDO, .3 * (.5 + .5 * cos(u * 14 * (1 - .2 * s) + .5 * sin(5 * s + onda))) ** 3 * chama);
          c = mix(c, PALIDO, .35 * exp(-((u / .07) ** 2)) * ss(.95, .5, s) * ss(.1, .3, s));
          c = mix(c, BASE, .85 * ss(.22, .02, s));
          if (!fora) c = mul(c, .92 - .34 * ss(.35, .95, au) * ss(.98, .7, s));
          for (const [gs, gu, gt] of gotas) {
            const ds = (s - gs) * ALT, du = (u - gu) * .42;
            c = mul(c, 1 - .3 * exp(-((ds + .9 * gt) ** 2 + du * du) / gt ** 2));
            c = mix(c, [255, 255, 255], .92 * exp(-(ds * ds + du * du) / (.75 * gt) ** 2));
          }
          return { p, a, c };
        });
      }
      for (let j = 0; j < 7; j++) {
        const pistilo = j === 6, h = pistilo ? .46 : .5, q = pistilo ? 0 : .13, x = q * cos(TAU * j / 6), z = q * sin(TAU * j / 6);
        this.tubo([monta(x * .4, 0, z * .4), monta(x, h * .5, z), monta(x * 1.15, h, z * 1.15)], pistilo ? [.05, .05, .07] : [.014, .018, .036],
          STEM, t => !pistilo && t > .45 ? [92, 62, 40] : [222, 218, 132], topo);
      }
    }
    folha(k) {
      const { r, sp } = this, az = TAU * k * .618, al = r.u(.7, 1.75), x = al * sin(az), z = al * cos(az) * .8;
      const e = [x, domo(x, z) - r.u(0, .55) - KNOT_Y, z];
      this.novo(LEAF, k / FOLHAS, e);
      const ns = floor(5 / sp), nv = max(5, floor(.55 / sp));
      const path = resample(bezier([[0, 0, 0], [e[0] * .2, e[1] * .35, e[2] * .2], [e[0] * .6, e[1] * .75, e[2] * .6], e], 60), ns);
      const out = unit([x, 0, z]), lado = unit(add(cross([0, 1, 0], out), mul(out, r.u(-.5, .5)))), w0 = r.u(.17, .25);
      this.folhaDe(ns, nv, LEAF, null, (i, j) => {
        const t = i / (ns - 1), v = -1 + 2 * j / (nv - 1), w = w0 * max(sin(PI * t ** 1.5), 0) ** .8;
        return { p: add(add(path[i], mul(lado, w * v)), mul(out, .1 * v * v)),
          c: mix([22, 56, 26], [116, 160, 66], clip(.2 + .6 * t - .3 * exp(-((v / .16) ** 2)) + .12 * cos(v * 16), 0, 1)) };
      });
    }
    ramo(k) {
      const { r, sp } = this, az = TAU * k * .618, al = 1.85 * Math.sqrt((k + .5) / RAMOS);
      let x = al * sin(az); const z = al * cos(az) * (cos(az) > 0 ? .55 : .85);
      if (z > 0) x *= .82;
      const fim = [x, domo(x, z) + (z < -.3 ? .75 + .35 * r.u() : .42 + .3 * r.u()), z];
      this.novo(BLOSSOM, k / RAMOS, [fim[0], fim[1] - KNOT_Y, fim[2]]);
      const path = this.caule(fim, .014, [116, 136, 60]);
      const cor = [[255, 246, 224], [255, 246, 224], [236, 150, 168], [188, 196, 134]][floor(r.u(0, 4))];
      const bola = this.g.esfera(max(30, floor(.1 / sp ** 2)));
      for (let j = 0; j < FLORZINHAS; j++) {
        const raiz = path[floor(40 * r.u(.8, .99))], e = add(raiz, mul(unit(add(r.v3(), [0, .9, 0])), r.u(.16, .44)));
        const n = max(4, floor(.5 / sp)), q = r.u(.032, .054), c = mul(cor, r.u(.85, 1.05)), N = [0, .5, .8];
        for (let i = 0; i < n; i++) this.ponto(mix(raiz, e, i / (n - 1)), [0, 0, 0], null, N, N, [104, 122, 54], STEM);
        for (const b of bola) this.ponto(e, mul(b, q), null, b, b, c, BLOSSOM);
      }
    }
    estado(t, fase) {
      return this.kind.map((kind, i) => {
        const [b0, fim] = TEMPOS[kind], planta = kind <= BLOSSOM, dur = (planta ? VOO : 1) * (fim - b0);
        let g = clip((t - b0 - this.delay[i] * (fim - b0 - dur)) / dur, 0, 1);
        const voa = planta ? (1 - g) ** 2.4 : 0, f = this.fase[i];
        const anda = 8.5 * voa - (planta ? .09 * sin(PI * clip((g - .62) / .38, 0, 1)) ** 2 : 0);
        const ent = mul(this.head[i], anda);
        ent[0] += .16 * voa * sin(5 * g + f);
        if (planta) g = g > 0 ? 1 : 0; else if (kind === PAPER) g = ss(0, 1, g);
        const tarde = BLOOM[0] + .35 * this.delay[i] * (BLOOM[1] - BLOOM[0]);
        const abre = ss(0, 1, (t - tarde) / (.65 * (BLOOM[1] - BLOOM[0]))) * (1 - .22 * (.5 - .5 * cos(fase + f * .3)));
        const k = .05 * (1 - voa);
        return { g, abre, ent, sx: k * sin(2 * fase + f), sz: k * cos(fase + f) };
      });
    }
  }

  class Petalas {
    constructor() {
      const r = sorteio(10), LIN = 13, COL = 10, g = [], c = [];
      for (let i = 0; i < LIN; i++) for (let j = 0; j < COL; j++) {
        const s = i / (LIN - 1), u = -1 + 2 * j / (COL - 1);
        g.push([.4 * sin(PI * (.1 + .82 * s)) ** .7 * u, .16 * u * u + .22 * (s - .5) ** 2, s - .5]);
        c.push(mix(mix(BASE, ROSA, ss(0, .35, s)), PALIDO, .7 * u * u));
      }
      this.g = g; this.c = c; this.n = Flores.prototype.normais(g, LIN, COL);
      const ordem = Array.from({ length: PETALAS }, (_, i) => i).sort(() => r.u() - .5);
      this.p = ordem.map((o, i) => ({ brilho: r.u(.82, 1.05), tam: r.u(.17, .3), eixo: unit(r.v3()), ang: r.u(0, TAU), deriva: r.u(0, TAU),
        gira: 2 + floor(r.u(0, 3)), sai: o / (PETALAS - 1) * (1 - VOO_P), volta: TAU * (i % 3) / 3 + r.n(.16), raio: r.u(.92, 1.14),
        ini: (i * .618) % 1, casa: (i % 2 ? -1 : 1) * r.u(.2, 1) ** .6, fundo: i % 4 ? -3.2 : 2.7 }));
    }
    cada(t, fase, larg, desvio, f) {
      const n = t < 1 ? PETALAS : CAINDO;
      for (let i = 0; i < n; i++) {
        const q = this.p[i], cai = (((q.ini + fase / TAU) % 1) + 1) % 1, fica = i < CAINDO;
        let pos = [q.casa * larg * .52 + desvio + .4 * sin(fase + q.deriva) + .14 * sin(3 * fase + q.deriva), 5.7 - 11.6 * cai, q.fundo];
        let tam = fica ? q.tam * ss(0, .03, cai) * ss(1, .97, cai) : 0, ang = q.ang + q.gira * fase;
        if (t < 1) {
          const p = clip((t - q.sai) / VOO_P, 0, 1), o = q.volta + TAU * 1.6 * p ** .85, R = q.raio * (1.3 + 2.3 * p ** .75);
          const h = -5.4 + 11.6 * p ** 1.15, z = R * cos(o), k = fica ? ss(.5, 1, t) : 0;
          pos = mix([R * sin(o), h * cos(TILT) - z * sin(TILT), h * sin(TILT) + z * cos(TILT)], pos, k);
          tam = tam * k + q.tam * ss(0, .08, p) * ss(1, .94, p) * (1 - k);
          if (fica) tam *= ss(.15, .9, abs(2 * k - 1));
          ang += 5 * p;
        }
        if (tam <= .01) continue;
        const [x, y, z] = q.eixo, c = cos(ang), s = sin(ang), d = 1 - c;
        const M = [c + x * x * d, x * y * d - z * s, x * z * d + y * s, y * x * d + z * s, c + y * y * d, y * z * d - x * s, z * x * d - y * s, z * y * d + x * s, c + z * z * d];
        const rot = v => [M[0] * v[0] + M[1] * v[1] + M[2] * v[2], M[3] * v[0] + M[4] * v[1] + M[5] * v[2], M[6] * v[0] + M[7] * v[1] + M[8] * v[2]];
        for (let k = 0; k < this.g.length; k++) f(add(mul(rot(this.g[k]), tam), pos), rot(this.n[k]), this.c[k], q.brilho);
      }
    }
  }

  const BRILHO = [0, .10, .08, .12, .05, .08, .40, .10], AMB = [0, .50, .42, .36, .66, .42, .50, .60];
  const pausa = () => new Promise(r => setTimeout(r));

  class Buque {
    constructor(tela, luz) {
      this.tela = tela; this.luz = luz; this.ctx = tela.getContext('2d'); this.lctx = luz.getContext('2d');
      this.petalas = new Petalas(); this.broche = new Image(); this.broche.src = 'broche.png'; this.seg = 0; this.rodando = false;
      const r = sorteio(8);
      this.poeira = Array.from({ length: 70 }, () => [r.u(), r.u(), r.u(), r.u(), 1 + floor(r.u(0, 2))]);
      addEventListener('resize', () => { clearTimeout(this.esp); this.esp = setTimeout(() => this.pronto && this.preparar(), 250); });
    }
    medir() {
      const W = max(innerWidth, 200), H = max(innerHeight, 200), largo = W > H * 1.05, fit = largo ? min(H * .66, W * .6) : min(W * .96, H * .5);
      const dpr = min(devicePixelRatio || 1, Math.sqrt(2.6e6 / (W * H)));
      this.cw = clip(round(fit * dpr / 125), 5, 8); this.ch = round(this.cw * 1.6);
      const esc = max(dpr, 5 * 125 / fit);              // telas pequenas ganham um pouco mais de resolução
      this.cols = Math.ceil(W * esc / this.cw); this.rows = Math.ceil(H * esc / this.ch);
      this.tela.width = this.cols * this.cw; this.tela.height = this.rows * this.ch;
      this.foco = fit * esc * DIST / VIEW;
      this.cx = this.tela.width * (largo ? .68 : .5); this.cy = this.tela.height * (largo ? .53 : .46);
      this.vcols = fit * esc / this.cw;
      const n = this.cols * this.rows;
      this.perto = new Float32Array(n); this.R = new Float32Array(n); this.G = new Float32Array(n); this.B = new Float32Array(n);
      this.qtd = new Uint16Array(n); this.m = new Uint8Array(n); this.m1 = new Float32Array(n); this.m2 = new Float32Array(n);
      this.img = this.ctx.createImageData(this.tela.width, this.tela.height); this.px = new Uint32Array(this.img.data.buffer);
      this.luz.width = 96; this.luz.height = max(40, round(96 * H / W)); this.limg = this.lctx.createImageData(96, this.luz.height);
      this.letras();
    }
    letras() {
      const { cw, ch } = this, c = document.createElement('canvas'), x = c.getContext('2d', { willReadFrequently: true });
      c.width = cw; c.height = ch;
      const todas = [...new Set(TOKENS.flat().join(''))];
      x.font = `bold ${round(cw / .55)}px Consolas, Menlo, "DejaVu Sans Mono", monospace`; x.textAlign = 'center'; x.textBaseline = 'middle';
      this.atlas = todas.map(l => {
        x.fillStyle = '#000'; x.fillRect(0, 0, cw, ch); x.fillStyle = '#fff'; x.fillText(l, cw / 2, ch / 2);
        const d = x.getImageData(0, 0, cw, ch).data;
        return Uint16Array.from({ length: cw * ch }, (_, i) => round(256 * (.56 + .44 * d[i * 4] / 255)));
      });
      this.vazio = todas.indexOf(' '); this.tok = TOKENS.flat().map(t => [...t].map(l => todas.indexOf(l)));
    }
    async preparar() {
      const vez = this.vez = (this.vez || 0) + 1;
      this.medir();
      const sp = .97 * VIEW / this.vcols;
      if (this.f && abs(this.f.sp / sp - 1) < .04) return;
      const f = new Flores(sp), N = f.n;
      const todos = new Uint32Array(N).map((_, i) => i);
      // guarda só os pontos que aparecem em algum momento: deixa a animação leve
      const vistos = async (momentos, folga) => {
        const v = new Uint8Array(N);
        for (const [t, fase] of momentos) {
          if (vez !== this.vez) return todos;
          this.projeta(f, todos, t, fase);
          for (let i = 0; i < N; i++) { const c = this.cel[i]; if (c >= 0 && this.prof[i] <= this.perto[c] + folga) v[i] = 1; }
          await pausa();
        }
        return todos.filter(i => v[i]);
      };
      this.alocar(N);
      const solto = this.rodando; this.rodando = false;
      const laco = await vistos(Array.from({ length: 16 }, (_, i) => [1, TAU * i / 16]), .12);
      const nasce = await vistos(Array.from({ length: 22 }, (_, i) => { const t = .04 + .96 * i / 21; return [t, TAU * (t - 1) * INTRO / LOOP]; }), .22);
      if (vez !== this.vez) return;
      this.f = f; this.laco = laco; this.nasce = nasce; this.pronto = true;
      if (solto) this.girar();
    }
    alocar(n) {
      n += PETALAS * 130; this.cel = new Int32Array(n); this.prof = new Float32Array(n);
      this.pos = new Float32Array(n * 3);
    }
    matriz(fase) {
      const y = GIRO * sin(fase), a = cos(y), b = sin(y), c = cos(TILT), d = sin(TILT);
      return [a, 0, b, d * b, c, -d * a, -c * b, d, c * a];
    }
    celula(i, x, y, z) {
      const p = DIST - z, k = this.foco / p, c = floor((this.cx + k * x) / this.cw), l = floor((this.cy - k * (y - MEIO)) / this.ch);
      this.pos[i * 3] = x; this.pos[i * 3 + 1] = y; this.pos[i * 3 + 2] = z; this.prof[i] = p;
      if (c < 0 || l < 0 || c >= this.cols || l >= this.rows || p < 1) { this.cel[i] = -1; return; }
      const q = this.cel[i] = l * this.cols + c;
      if (p < this.perto[q]) this.perto[q] = p;
    }
    projeta(f, ids, t, fase) {
      const est = this.est = f.estado(t, fase), M = this.matriz(fase), d = f.d, nasce = t < 1;
      this.perto.fill(Infinity);
      for (let i = 0; i < ids.length; i++) {
        const id = ids[i], o = id * PASSO, e = est[f.item[id]];
        if (nasce && (e.g <= 0 || d[o + 15] > 1.25 * e.g)) { this.cel[i] = -1; continue; }
        const r = nasce && f.mat[id] === PAPER ? .3 + .7 * e.g : 1, a = e.abre, b = d[o + 16];
        const x = d[o] * r + d[o + 3] * a + e.sx * b + e.ent[0], y = KNOT_Y + d[o + 1] + d[o + 4] * a + e.ent[1], z = d[o + 2] * r + d[o + 5] * a + e.sz * b + e.ent[2];
        this.celula(i, M[0] * x + M[2] * z, M[3] * x + M[4] * y + M[5] * z, M[6] * x + M[7] * y + M[8] * z);
      }
      return M;
    }
    pinta(i, mat, nx, ny, nz, cr, cg, cb, novo, fase) {
      const c = this.cel[i], x = this.pos[i * 3], y = this.pos[i * 3 + 1], z = this.pos[i * 3 + 2];
      const vl = 1 / hypot(x, y, DIST - z), vx = -x * vl, vy = -y * vl, vz = (DIST - z) * vl;
      let l = 1 / (hypot(nx, ny, nz) || 1);
      if (nx * vx + ny * vy + nz * vz < 0) l = -l;
      nx *= l; ny *= l; nz *= l;
      const k = nx * LUZ[0] + ny * LUZ[1] + nz * LUZ[2], dif = max((k + .3) / 1.3, 0);
      const hx = LUZ[0] + vx, hy = LUZ[1] + vy, hz = LUZ[2] + vz, esp = (nx * hx + ny * hy + nz * hz) / hypot(hx, hy, hz);
      const sol = ss(-.35, .35, sin((x * .8 + y * .6 - z * .25 + .9 * sin(fase)) * 1.55 + .9) + .45);
      const atrav = mat === TULIP || mat === PETAL || mat === LEAF ? max(-k, 0) : 0;
      const luz = (AMB[mat] + (1.12 - AMB[mat]) * dif + .42 * atrav) * (1 - .3 * (1 - sol)) / 255;
      const br = esp > .7 ? 255 * BRILHO[mat] * sol * esp ** 20 : 0;
      this.R[c] += cr * luz * (228 + 27 * sol) + br + 255 * novo;
      this.G[c] += cg * luz * (184 + 48 * sol) + br + 214 * novo;
      this.B[c] += cb * luz * (170 + 28 * sol) + br + 140 * novo;
      this.qtd[c]++;
      if (this.prof[i] === this.perto[c]) this.m[c] = mat;
    }
    borra(src, dst, n, passo, linhas, salto, r) {   // média móvel numa direção
      const k = 1 / (2 * r + 1);
      for (let l = 0; l < linhas; l++) {
        const b = l * salto, em = i => src[b + clip(i, 0, n - 1) * passo];
        let s = 0;
        for (let i = -r; i <= r; i++) s += em(i);
        for (let i = 0; i < n; i++) { dst[b + i * passo] = s * k; s += em(i + r + 1) - em(i - r); }
      }
    }
    quadro(seg) {
      const { f, cols, rows, cw, ch, perto, R, G, B, qtd, m, m1, m2 } = this, t = min(seg / INTRO, 1), fase = TAU * (seg - INTRO) / LOOP;
      const ids = t >= 1 ? this.laco : this.nasce, n = ids.length, d = f.d, M = this.projeta(f, ids, t, fase), est = this.est;
      const larg = VIEW * cols / this.vcols, desvio = (this.tela.width / 2 - this.cx) * DIST / this.foco, pet = [];
      let i = n;
      this.petalas.cada(t, fase, larg, desvio, (p, nr, c, b) => { this.celula(i++, p[0], p[1], p[2]); pet.push(nr, c, b); });
      R.fill(0); G.fill(0); B.fill(0); qtd.fill(0); m.fill(0);
      const fimInt = ss(1, .85, t);
      for (let q = 0; q < n; q++) {
        const c = this.cel[q];
        if (c < 0 || this.prof[q] > perto[c] + .045) continue;
        const id = ids[q], o = id * PASSO, e = est[f.item[id]], a = e.abre, mat = f.mat[id];
        const x = d[o + 6] + (d[o + 9] - d[o + 6]) * a, y = d[o + 7] + (d[o + 10] - d[o + 7]) * a, z = d[o + 8] + (d[o + 11] - d[o + 8]) * a;
        let novo = 0;
        if (t < 1) {
          if (mat === PAPER) novo = .95 * exp(-(1.25 * e.g - d[o + 15]) / .07) * ss(1, .8, e.g);
          else if (mat === TULIP) novo = .95 * .75 * a * (1 - a) * fimInt;
        }
        this.pinta(q, mat, M[0] * x + M[2] * z, M[3] * x + M[4] * y + M[5] * z, M[6] * x + M[7] * y + M[8] * z, d[o + 12], d[o + 13], d[o + 14], novo, fase);
      }
      const brilhoP = .14 * (1 - ss(.6, 1, t));
      for (let q = n, k = 0; q < i; q++, k += 3) {
        const c = this.cel[q];
        if (c < 0 || this.prof[q] > perto[c] + .045) continue;
        const nr = pet[k], co = pet[k + 1], b = pet[k + 2];
        this.pinta(q, PETAL, nr[0], nr[1], nr[2], co[0] * b, co[1] * b, co[2] * b, brilhoP, fase);
      }
      // sombra de contato e contorno
      const N = cols * rows, cheio = c => m[c] && m[c] !== PETAL ? perto[c] : 99;
      for (let c = 0; c < N; c++) m1[c] = min(cheio(c), 20);
      const raio = max(2, round(.16 / VIEW * this.vcols));
      this.borra(m1, m2, cols, 1, rows, cols, raio); this.borra(m2, m1, rows, cols, cols, 1, max(1, round(raio * cw / ch)));
      const px = this.px, W = this.tela.width, ramp = 1.55 * (.55 + .45 * ss(0, .7, t));
      px.fill(0);
      for (let l = 0, c = 0; l < rows; l++) for (let k = 0; k < cols; k++, c++) {
        const mat = m[c];
        if (!mat) continue;
        let v = ramp / qtd[c];
        if (mat !== PETAL) {
          const p = perto[c], viz = min(l ? cheio(c - cols) : 99, l < rows - 1 ? cheio(c + cols) : 99, k ? cheio(c - 1) : 99, k < cols - 1 ? cheio(c + 1) : 99);
          v *= (1 - .62 * ss(.02, .85, min(p, 20) - m1[c])) * (1 - .52 * ss(.06, .35, p - viz));
        }
        let r = R[c] * v, g = G[c] * v, b = B[c] * v;
        const top = max(r, g, b);
        if (top > 255) { const q = 255 / top; r *= q; g *= q; b *= q; }
        const claro = .3 * r + .59 * g + .11 * b, tk = this.tok[mat * 3 + (claro > 52) + (claro > 118)];
        const gl = this.atlas[claro < 6 ? this.vazio : tk[(k + 5 * l) % tk.length]];
        for (let y = 0, s = 0, o = l * ch * W + k * cw; y < ch; y++, o += W) for (let x = 0; x < cw; x++, s++) {
          const q = gl[s];
          px[o + x] = 0xff000000 | (b * q >> 8) << 16 | (g * q >> 8) << 8 | (r * q >> 8);
        }
      }
      this.ctx.putImageData(this.img, 0, 0);
      this.raios(fase, t); this.po(fase, t); this.prende(M, fase, t);
    }
    raios(fase, t) {
      const w = 96, h = this.luz.height, d = this.limg.data, asp = h / w, forca = .3 * ss(.15, .95, t), mx = this.cx / this.tela.width;
      const a1 = .9 * sin(fase), a2 = 1.3 * sin(fase + 1), zoom = asp < 1 ? 1.78 / asp : 1;
      for (let j = 0, o = 0; j < h; j++) for (let i = 0; i < w; i++, o += 4) {
        const x = i / w, y = j / h * 1.78, X = x * (asp < 1 ? zoom * .6 : 1), an = Math.atan2(y + .2, X + .25);
        const fe = clip(.5 + .28 * sin(an * 23 + a1) + .22 * sin(an * 41 - a2), 0, 1) ** 2 * ss(2, .25, hypot(X + .25, y + .2));
        const dx = (x - mx) * (asp < 1 ? zoom : 1), q = forca * (.75 * fe + .55 * exp(-(dx * dx / .16 + (y - .72) ** 2 / .3)));
        const gr = ((i * 7 + j * 13) % 5) / 5;
        d[o] = max(255 * q, 5) + gr; d[o + 1] = max(176 * q, 5) + gr; d[o + 2] = max(104 * q, 5) + gr; d[o + 3] = 255;
      }
      this.lctx.putImageData(this.limg, 0, 0);
    }
    po(fase, t) {
      const c = this.ctx, W = this.tela.width, H = this.tela.height;
      c.fillStyle = 'rgb(255,206,130)'; c.font = `${round(this.cw * 2.6)}px Consolas, monospace`; c.textAlign = 'center'; c.textBaseline = 'middle';
      for (const [x, y, des, gl, vel] of this.poeira) {
        const em = (((y - vel * fase / TAU) % 1) + 1) % 1, X = (x + .02 * sin(fase + TAU * des)) * W, Y = em * H;
        const l = floor(Y / this.ch), k = floor(X / this.cw);
        if (l < 0 || k < 0 || l >= this.rows || k >= this.cols || this.m[l * this.cols + k]) continue;
        c.globalAlpha = (.5 + .5 * sin(3 * fase + TAU * gl)) ** 2 * sin(PI * em) * ss(.3, 1, t);
        c.fillText('.+*'[floor(gl * 3)], X, Y);
      }
      c.globalAlpha = 1;
    }
    // broche preso no laco: a imagem broche.png acompanha o giro do buque
    prende(M, fase, t) {
      const b = this.broche, p = clip((t - .88) / .12, 0, 1);
      if (!p || !b.complete || !b.naturalWidth) return;
      const y0 = KNOT_Y + .02, z0 = .72, x = M[2] * z0, y = M[4] * y0 + M[5] * z0, z = M[7] * y0 + M[8] * z0;
      const k = this.foco / (DIST - z), lado = 1.0 * k * (1 + 2.7 * (p - 1) ** 3 + 1.7 * (p - 1) ** 2), c = this.ctx;
      c.save();
      c.translate(this.cx + k * x, this.cy - k * (y - MEIO)); c.rotate(-.1 + .05 * sin(2 * fase)); c.scale(M[0], 1);
      c.imageSmoothingQuality = 'high'; c.shadowColor = 'rgba(0,0,0,.6)'; c.shadowBlur = k * .08; c.shadowOffsetY = k * .05;
      c.drawImage(b, -lado / 2, -lado / 2, lado, lado);
      c.restore();
    }
    tocar() {
      this.seg = matchMedia('(prefers-reduced-motion: reduce)').matches ? INTRO : 0;
      this.girar();
    }
    girar() {
      cancelAnimationFrame(this.raf); this.rodando = true;
      const parado = matchMedia('(prefers-reduced-motion: reduce)').matches;
      let antes = 0;
      const passo = agora => {
        if (!this.rodando) return;
        this.raf = requestAnimationFrame(passo);
        if (antes && agora - antes < 30) return;         // ~30 quadros por segundo, como no original
        if (antes) this.seg += min((agora - antes) / 1000, .1);
        antes = agora;
        this.quadro(this.seg);
        if (parado) { cancelAnimationFrame(this.raf); }
      };
      this.raf = requestAnimationFrame(passo);
    }
  }
  window.Buque = Buque;
})();
