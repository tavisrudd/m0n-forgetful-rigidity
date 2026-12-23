'use strict';
// Working figures for "Combinatorial Rigidity of Forgetful-Map Graphs on M_{0,n}(F)".
// transversals: common transversals of two disjoint fibres as the field grows (after Theorem 1.1).
// clique:       ten configurations that pairwise agree under one forgetful map (after Theorem 3.1).
// Every value is computed from the definitions by exact arithmetic in the finite field.
function createPlateControls($, element) {
  const SVG = 'http://www.w3.org/2000/svg', READ = 'paper/m0n-forgetful-rigidity/read/';
  let current = null;

  // The field with q elements as 0, ..., q-1. For q = 8 and 9 the base-p digits are the coefficients of a
  // polynomial in t, with t^3 = t + 1 and t^2 = -1 as in Appendix A of the paper.
  function field(q) {
    const [p, tail] = { 8: [2, [1, 1, 0]], 9: [3, [2, 0]] }[q] || [q, [0]], e = q === p ? 1 : tail.length;
    const digits = a => Array.from({ length: e }, (_, i) => Math.floor(a / p ** i) % p);
    const number = v => v.reduce((sum, c, i) => sum + c * p ** i, 0);
    const table = f => Array.from({ length: q }, (_, a) => Array.from({ length: q }, (_, b) => f(a, b)));
    const minus = table((a, b) => number(digits(a).map((x, i) => (x - digits(b)[i] + p) % p)));
    const times = table((a, b) => {
      if (e === 1) return a * b % p;
      const r = Array(2 * e - 1).fill(0);
      digits(a).forEach((x, i) => digits(b).forEach((y, j) => { r[i + j] += x * y; }));
      for (let k = 2 * e - 2; k >= e; k--) tail.forEach((c, i) => { r[k - e + i] += r[k] * c; });
      return number(r.slice(0, e).map(x => x % p));
    });
    const inverse = times.map(row => row.indexOf(1));
    const name = a => {
      if (e === 1) return String(a);
      const terms = digits(a).map((c, i) => !c ? '' : i === 0 ? String(c) : (c > 1 ? c : '') + ['', 't', 't²'][i]);
      return terms.filter(Boolean).reverse().join('+') || '0';
    };
    return { minus, times, name, over: (a, b) => times[a][inverse[b]] };
  }

  // All of M_{0,n}(F_q) with its fibres. A configuration is (0, 1, ∞, x_1, ..., x_{n-3}); ∞ is the number q.
  function space(n, q) {
    const f = field(q), points = [], fibres = [], through = [];
    const grow = tuple => {
      if (tuple.length === n) { points.push(tuple); return; }
      for (let x = 2; x < q; x++) if (!tuple.includes(x)) grow([...tuple, x]);
    };
    grow([0, 1, q]);
    // a - b in homogeneous coordinates, so that ∞ needs no case of its own in the cross-ratio.
    const gap = (a, b) => a === q ? 1 : b === q ? f.minus[0][1] : f.minus[a][b];
    const ratio = (a, b, c, x) => f.over(f.times[gap(x, a)][gap(b, c)], f.times[gap(x, c)][gap(b, a)]);
    points.forEach(() => through.push([]));
    for (let i = 0; i < n; i++) {
      const found = new Map();
      points.forEach((point, v) => {
        const [a, b, c, ...rest] = point.filter((_, k) => k !== i);
        const key = rest.map(x => ratio(a, b, c, x)).join();
        if (!found.has(key)) found.set(key, []);
        found.get(key).push(v);
      });
      for (const members of found.values()) {
        members.forEach(v => through[v].push(fibres.length));
        fibres.push({ forgets: i, members });
      }
    }
    // For one fibre: the fibres that meet it, and the common transversals with every fibre disjoint from it.
    function transversals(home) {
      const meets = new Set(fibres[home].members.flatMap(v => through[v])), shared = new Map();
      for (const m of meets) if (m !== home) for (const w of fibres[m].members) for (const other of through[w])
        if (other !== m && !meets.has(other)) {
          if (!shared.has(other)) shared.set(other, new Set());
          shared.get(other).add(m);
        }
      return { meets, shared };
    }
    return { f, points, fibres, through, transversals };
  }

  function drawn(name, attributes, text) {
    const el = document.createElementNS(SVG, name);
    for (const [key, value] of Object.entries(attributes)) el.setAttribute(key, value);
    if (text !== undefined) el.textContent = text;
    return el;
  }

  // A row of buttons of which one is pressed. The buttons stay, and only their state changes.
  function choice(row, items, get, set) {
    row.append(...items.map(([value, label]) => {
      const b = element('button', label);
      b.type = 'button';
      b.dataset.value = String(value);
      b.onclick = () => { set(value); current.draw(); };
      return b;
    }));
    return () => { for (const b of row.querySelectorAll('button')) b.setAttribute('aria-pressed', String(b.dataset.value === String(get()))); };
  }
  function rows(body, data) {
    body.replaceChildren(...data.map(({ cells, now }) => {
      const row = element('tr', '');
      if (now) row.className = 'now';
      row.append(...cells.map(value => element('td', String(value))));
      return row;
    }));
  }

  const ORDERS = [7, 8, 9, 11];
  // What Theorem 1.1 and Table 4 say about each graph.
  const RIGID = {
    6: { 7: 'yes, by computation', 8: 'no, twice as many', 9: 'yes, by computation', 11: 'yes, by this test' },
    7: { 7: 'yes, by computation', 8: 'yes, by this test', 9: 'yes, by this test', 11: 'yes, by this test' },
  };
  const spaces = new Map();
  function counted(n, q) {
    const key = n + ',' + q;
    if (!spaces.has(key)) {
      const s = space(n, q);
      let same = 0, different = 0, home = -1, best = -1;
      s.fibres.forEach((fibre, i) => {
        let near = 0;
        for (const [other, by] of s.transversals(i).shared) {
          if (s.fibres[other].forgets === fibre.forgets) same = Math.max(same, by.size);
          else {
            different = Math.max(different, by.size);
            if (s.fibres[other].forgets === n - 2) near = Math.max(near, by.size);
          }
        }
        // The first fibre shown forgets the last marking and has a partner with as many transversals as possible.
        if (fibre.forgets === n - 1 && near > best) { best = near; home = i; }
      });
      const { meets, shared } = s.transversals(home);
      const partners = {};
      for (const [kind, forgets] of [['same', n - 1], ['different', n - 2]])
        partners[kind] = s.fibres.map((fibre, i) => i).filter(i => i !== home && s.fibres[i].forgets === forgets && !meets.has(i));
      spaces.set(key, { ...s, same, different, home, shared, partners });
    }
    return spaces.get(key);
  }

  function transversals(box) {
    box.innerHTML =
      '<p>Choose two disjoint fibres. How many fibres meet both? The graph alone gives this number. Can it tell whether the two fibres forget the same marking?</p>' +
      '<div class="figure-controls" id="markings" role="group" aria-label="Number of markings"></div>' +
      '<div class="figure-controls" id="order" role="group" aria-label="Field size"></div>' +
      '<div class="figure-controls" id="classes" role="group" aria-label="Classes of the two fibres"></div>' +
      '<svg class="tr-svg" viewBox="0 0 460 214" role="img"></svg>' +
      '<div class="figure-controls"><label for="partner">Second fibre</label>' +
      '<input id="partner" type="range" min="1" step="1"><span id="partnerValue"></span></div>' +
      '<p id="result" class="figure-result" role="status"></p>' +
      '<table><thead><tr><th>Field size</th><th>Same class</th><th>Different classes</th><th>Only the expected symmetries?</th></tr></thead><tbody id="orders"></tbody></table>' +
      '<p id="verdict"></p>' +
      '<p><a data-passage href="' + READ + '#lem:transversals">Read the lemma that proves both counts →</a></p>';
    let n = 6, q = 11, kind = 'same', partner = null;
    const el = id => box.querySelector('#' + id);
    const pressed = [
      choice(el('markings'), [[6, 'n = 6'], [7, 'n = 7']], () => n, v => { n = v; partner = null; }),
      choice(el('order'), ORDERS.map(v => [v, 'q = ' + v]), () => q, v => { q = v; partner = null; }),
      choice(el('classes'), [['same', 'Same class'], ['different', 'Different classes']], () => kind, v => { kind = v; partner = null; }),
    ];
    el('partner').oninput = () => { partner = Number(el('partner').value) - 1; draw(); };

    function draw() {
      pressed.forEach(update => update());
      const s = counted(n, q), list = s.partners[kind], number = i => s.shared.get(i)?.size || 0;
      if (partner === null) partner = list.findIndex(i => number(i) === Math.max(...list.map(number)));
      const first = s.fibres[s.home], second = s.fibres[list[partner]], by = [...(s.shared.get(list[partner]) || [])];
      const value = x => x === q ? '∞' : s.f.name(x);
      const shown = fibre => '(' + s.points[fibre.members[0]].map((x, i) => i === fibre.forgets ? '·' : value(x)).join(', ') + ')';
      const across = (fibre, k) => 230 + (k - (fibre.members.length - 1) / 2) * (fibre.members.length > 5 ? 62 : 82);
      const place = v => first.members.includes(v) ? [across(first, first.members.indexOf(v)), 62] : [across(second, second.members.indexOf(v)), 152];
      const svg = el('partner').closest('.mfg').querySelector('.tr-svg');
      svg.replaceChildren(drawn('text', { x: 230, y: 14, class: 'cap' }, 'forgets marking ' + (first.forgets + 1) + ': ' + shown(first)),
        drawn('text', { x: 230, y: 202, class: 'cap' }, 'forgets marking ' + (second.forgets + 1) + ': ' + shown(second)));
      for (const [fibre, y] of [[first, 62], [second, 152]])
        svg.append(drawn('line', { x1: across(fibre, 0) - 22, y1: y, x2: across(fibre, fibre.members.length - 1) + 22, y2: y, class: 'fibre' }));
      by.forEach((m, k) => {
        const ends = s.fibres[m].members.filter(v => first.members.includes(v) || second.members.includes(v)).map(place);
        ends.sort((a, b) => a[1] - b[1]);
        const [[x1, y1], [x2, y2]] = ends, at = kind === 'same' ? .5 : .3 + .4 * k / Math.max(1, by.length - 1);
        svg.append(drawn('line', { x1, y1, x2, y2, class: 'joins' }));
        const x = x1 + (x2 - x1) * at, y = y1 + (y2 - y1) * at;
        svg.append(drawn('circle', { cx: x, cy: y, r: 9, class: 'tag' }), drawn('text', { x, y }, s.fibres[m].forgets + 1));
      });
      const used = new Set(by.flatMap(m => s.fibres[m].members));
      for (const [fibre, y, label] of [[first, 62, 38], [second, 152, 177]]) fibre.members.forEach((v, k) => {
        svg.append(drawn('circle', { cx: across(fibre, k), cy: y, r: 5.5, class: used.has(v) ? 'point met' : 'point' }),
          drawn('text', { x: across(fibre, k), y: label }, value(s.points[v][fibre.forgets])));
      });
      const count = by.length, fibres = count + (count === 1 ? ' fibre meets' : ' fibres meet') + ' both.';
      svg.setAttribute('aria-label', 'Two disjoint fibres drawn as rows of ' + first.members.length + ' points. ' +
        (count ? count + ' lines join them, one for each fibre that meets both.' : 'No line joins them.'));
      el('partner').max = list.length;
      el('partner').value = partner + 1;
      el('partnerValue').textContent = (partner + 1) + ' of ' + list.length;
      el('partner').setAttribute('aria-valuetext', (partner + 1) + ' of ' + list.length + ', forgets marking ' + (second.forgets + 1) + ': ' + shown(second));
      const decides = count > s.different;
      el('result').classList.toggle('figure-cool', decides);
      el('result').classList.toggle('figure-warm', !decides);
      el('result').textContent = fibres + ' ' + (decides
        ? 'Two fibres of different classes here never share more than ' + s.different + ', so these two are in the same class.'
        : count === 0
          ? 'This number occurs in the same class and in different classes, so it decides nothing.'
          : kind === 'same'
            ? 'Fibres of different classes can share as many as ' + s.different + ', so this number does not decide.'
            : 'The largest number for different classes here is ' + s.different + '.');
      rows(el('orders'), ORDERS.map(order => {
        const c = counted(n, order);
        return { cells: ['q = ' + order, '0 or ' + c.same, 'at most ' + c.different, RIGID[n][order]], now: order === q };
      }));
      const separates = s.same > s.different;
      el('verdict').textContent = separates
        ? 'For n = ' + n + ' and q = ' + q + ' the test works: ' + s.same + ' is more than ' + s.different + '. Linking all pairs above ' + s.different + ' gathers the fibres into their ' + n + ' classes.'
        : 'For n = ' + n + ' and q = ' + q + ' the test fails: ' + s.same + ' is not more than ' + s.different + '. ' + (q === 8 && n === 6
          ? 'Here the graph really has extra symmetries.'
          : 'The theorem still holds here, but a computer check replaces this argument.');
    }
    return { draw, save: () => ({ n, q, kind, partner }), restore: state => { ({ n, q, kind, partner } = state); draw(); } };
  }

  function clique(box) {
    box.innerHTML =
      '<p>These ten configurations of five points are Table 3 of the paper, taken in a finite field. Does every pair agree under one of the five forgetful maps?</p>' +
      '<div class="figure-controls" id="order" role="group" aria-label="Field size"></div>' +
      '<p id="root"></p>' +
      '<div class="figure-controls" id="coordinate" role="group" aria-label="Coordinate"></div>' +
      '<svg class="cl-svg" viewBox="0 0 460 330" role="img"></svg>' +
      '<div class="figure-controls"><label for="point">Point</label>' +
      '<input id="point" type="range" min="1" max="10" step="1"><span id="pointValue"></span></div>' +
      '<p id="result" class="figure-result" role="status"></p>' +
      '<table><thead><tr><th>Coordinate</th><th id="valueOf">Value</th><th>Points with the same value</th></tr></thead><tbody id="partners"></tbody></table>' +
      '<p id="count"></p>' +
      '<p><a data-passage href="' + READ + '#proof-thm:ten-clique">Read the proof of the bound →</a></p>';
    const NAMES = ['c₀ = x', 'c₁ = y', 'c₂ = x/y', 'c₃ = (x−1)/(y−1)', 'c₄ = c₂/c₃'], ROOT = { 7: 2, 13: 3, 19: 7 };
    const SUBS = '₀₁₂₃₄₅₆₇₈₉', label = i => 'P' + String(i + 1).replace(/\d/g, d => SUBS[d]);
    const models = new Map();
    function model(q) {
      if (!models.has(q)) {
        const f = field(q), w = ROOT[q], add = (a, b) => (a + b) % q, less = (a, b) => f.minus[a][b];
        const third = a => f.over(a, 3), up = add(w, 1), down = less(0, up), minus = less(0, w), two = add(w, 2), rest = less(1, w);
        const pairs = [[minus, up], [minus, down], [minus, third(rest)], [minus, rest], [w, up], [w, down],
          [third(two), up], [third(two), third(rest)], [two, rest], [two, up]];
        const word = ([x, y]) => {
          const c2 = f.over(x, y), c3 = f.over(less(x, 1), less(y, 1));
          return [x, y, c2, c3, f.over(c2, c3)];
        };
        const all = [];
        for (let x = 2; x < q; x++) for (let y = 2; y < q; y++) if (x !== y) all.push([x, y]);
        const words = pairs.map(word), agree = (v, u) => v.filter((a, i) => a === u[i]).length;
        const others = all.filter(p => !pairs.some(r => r[0] === p[0] && r[1] === p[1]));
        models.set(q, { pairs, words, others: others.length, joined: Math.max(...others.map(p => words.filter(u => agree(word(p), u)).length)) });
      }
      return models.get(q);
    }
    let q = 7, map = 0, point = 0;
    const el = id => box.querySelector('#' + id);
    const pressed = [
      choice(el('order'), Object.keys(ROOT).map(v => [Number(v), 'q = ' + v]), () => q, v => { q = v; }),
      choice(el('coordinate'), NAMES.map((name, i) => [i, name]), () => map, v => { map = v; }),
    ];
    el('point').oninput = () => { point = Number(el('point').value) - 1; draw(); };

    function draw() {
      pressed.forEach(update => update());
      const { pairs, words, others, joined } = model(q);
      const at = i => [230 + 142 * Math.sin(i * Math.PI / 5), 165 - 138 * Math.cos(i * Math.PI / 5)];
      const line = (i, j, cls) => { const [x1, y1] = at(i), [x2, y2] = at(j); return drawn('line', { x1, y1, x2, y2, class: cls }); };
      const svg = box.querySelector('.cl-svg'), light = [], heavy = [], own = [];
      let edges = 0, chosen = 0;
      for (let i = 0; i < 10; i++) for (let j = 0; j < i; j++) {
        const shared = words[i].flatMap((a, c) => a === words[j][c] ? [c] : []);
        if (!shared.length) continue;
        edges++;
        if (shared.includes(map)) { chosen++; heavy.push(line(i, j, 'shared')); }
        else (i === point || j === point ? own : light).push(line(i, j, i === point || j === point ? 'own' : 'edge'));
      }
      svg.replaceChildren(...light, ...own, ...heavy);
      pairs.forEach((pair, i) => {
        const [x, y] = at(i);
        svg.append(drawn('ellipse', { cx: x, cy: y, rx: 36, ry: 15, class: i === point ? 'disc chosen' : 'disc' }), drawn('text', { x, y }, '(' + pair.join(', ') + ')'));
      });
      const groups = new Map();
      words.forEach((w, i) => groups.set(w[map], [...(groups.get(w[map]) || []), label(i)]));
      const sizes = [...groups.values()].sort((a, b) => b.length - a.length);
      svg.setAttribute('aria-label', 'Ten points on a circle, each pair joined. Heavy lines join points with the same value of ' + NAMES[map] + ': ' + sizes.map(g => g.join(' ')).join('; ') + '.');
      el('point').value = point + 1;
      el('pointValue').textContent = label(point) + ' = (' + pairs[point].join(', ') + ')';
      el('point').setAttribute('aria-valuetext', 'P' + (point + 1) + ' = (' + pairs[point].join(', ') + ')');
      el('root').textContent = 'Here ω = ' + ROOT[q] + ', since ' + ROOT[q] + '² + ' + ROOT[q] + ' + 1 = ' + (ROOT[q] ** 2 + ROOT[q] + 1) + ' is a multiple of ' + q + '.';
      el('valueOf').textContent = 'Value at ' + label(point);
      rows(el('partners'), words[point].map((a, c) => ({
        cells: [NAMES[c], a, words.flatMap((w, i) => i !== point && w[c] === a ? [label(i)] : []).join(', ')], now: c === map })));
      const whole = edges === 45;
      el('result').classList.toggle('figure-cool', whole);
      el('result').classList.toggle('figure-warm', !whole);
      el('result').textContent = NAMES[map] + ' puts the ten points into groups of ' + sizes.map(g => g.length).join(', ') + '. That accounts for ' + chosen + ' of the 45 pairs. The group of ' +
        el('pointValue').textContent + ' has ' + groups.get(words[point][map]).length + ' points.';
      el('count').textContent = 'The five coordinates together account for ' + edges + ' of the 45 pairs, each pair once. No value is shared by all ten, so this clique lies in no fibre. ' +
        'Each of the other ' + others + ' points over this field is joined to at most ' + joined + ' of the ten.';
    }
    return { draw, save: () => ({ q, map, point }), restore: state => { ({ q, map, point } = state); draw(); } };
  }

  const scenes = { transversals, clique };
  const captions = {
    transversals: 'Each row is a fibre: all markings are fixed except the forgotten one, whose values label the points. A line is a third fibre that meets both rows, and its number is the marking that it forgets. All counts are exact, and the table takes the largest over all pairs of disjoint fibres. The proof needs the same-class count to be the larger one.',
    clique: 'All 45 pairs are joined. Heavy lines show the pairs that agree in the chosen coordinate. The theorem says that no clique outside a fibre has more than ten points, over any field. The picture shows one clique that reaches ten and does not prove the bound.',
  };
  return {
    show(scene) {
      current = null;
      if (!scenes[scene]) return;
      const box = element('div', '', 'figure-body mfg');
      $('model').replaceChildren(box);
      $('caption').textContent = captions[scene];
      current = scenes[scene](box);
      current.scene = scene;
      current.draw();
    },
    save: () => current ? { scene: current.scene, state: current.save() } : null,
    restore(scene, saved) { if (current && saved?.scene === scene) current.restore(saved.state); },
  };
}
