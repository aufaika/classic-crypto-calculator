/* ========= Utils ========= */
const A = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";
const mod = (n, m) => ((n % m) + m) % m;

function onlyLettersUpper(s) {
  return (s || "").toUpperCase().replace(/[^A-Z]/g, "");
}

function cleanKeyLetters(s) {
  return [...new Set(onlyLettersUpper(s).split(""))].join("");
}

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return Math.abs(a);
}

function egcd(a, b) {
  let [old_r, r] = [a, b];
  let [old_s, s] = [1, 0];
  let [old_t, t] = [0, 1];

  while (r !== 0) {
    const q = Math.floor(old_r / r);
    [old_r, r] = [r, old_r - q * r];
    [old_s, s] = [s, old_s - q * s];
    [old_t, t] = [t, old_t - q * t];
  }
  return { g: old_r, x: old_s, y: old_t };
}

function modInv(a, m) {
  const { g, x } = egcd(mod(a, m), m);
  if (g !== 1) return null;
  return mod(x, m);
}

function idx(ch) {
  return A.indexOf(ch);
}

function ch(i) {
  return A[mod(i, 26)];
}

/**
 * mapLettersPreserve
 * - preserveNonLetters = true: non-letters remain as-is, letters are processed in-place
 * - preserveNonLetters = false: output letters only
 */
function mapLettersPreserve(text, fn, preserveNonLetters = true) {
  const up = (text || "").toUpperCase();
  let j = 0;
  const letters = up.replace(/[^A-Z]/g, "");
  let out = "";

  for (let i = 0; i < up.length; i++) {
    const c = up[i];
    if (/[A-Z]/.test(c)) {
      out += fn(letters[j], j, letters);
      j++;
    } else {
      out += preserveNonLetters ? c : "";
    }
  }
  return out;
}

/* ========= Vigenere ========= */
function vigenereEncrypt(text, key, preserve) {
  key = onlyLettersUpper(key);
  if (!key) throw new Error("Vigenere key cannot be empty.");

  return mapLettersPreserve(
    text,
    (c, j) => {
      const k = idx(key[j % key.length]);
      return ch(idx(c) + k);
    },
    preserve,
  );
}

function vigenereDecrypt(text, key, preserve) {
  key = onlyLettersUpper(key);
  if (!key) throw new Error("Vigenere key cannot be empty.");

  return mapLettersPreserve(
    text,
    (c, j) => {
      const k = idx(key[j % key.length]);
      return ch(idx(c) - k);
    },
    preserve,
  );
}

/* ========= Affine ========= */
function affineEncrypt(text, a, b, preserve) {
  a = Number(a);
  b = Number(b);

  if (gcd(a, 26) !== 1) {
    throw new Error(
      "Parameter 'a' must be coprime with 26 (e.g., 1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25).",
    );
  }

  return mapLettersPreserve(
    text,
    (c) => {
      const x = idx(c);
      return ch(a * x + b);
    },
    preserve,
  );
}

function affineDecrypt(text, a, b, preserve) {
  a = Number(a);
  b = Number(b);

  if (gcd(a, 26) !== 1) {
    throw new Error("Parameter 'a' must be coprime with 26.");
  }

  const ainv = modInv(a, 26);
  if (ainv === null) throw new Error("Parameter 'a' has no inverse modulo 26.");

  return mapLettersPreserve(
    text,
    (c) => {
      const y = idx(c);
      return ch(ainv * (y - b));
    },
    preserve,
  );
}

/* ========= Playfair (26 letters) =========
   Matrix: 5 rows x 6 cols = 30 slots.
   We fill A–Z (26 chars); 4 slots remain unused ("·").
*/
function buildPlayfair26Matrix(key) {
  const k = cleanKeyLetters(key);
  const seen = new Set();
  const seq = [];

  for (const c of k) {
    if (!seen.has(c)) {
      seen.add(c);
      seq.push(c);
    }
  }

  for (const c of A) {
    if (!seen.has(c)) {
      seen.add(c);
      seq.push(c);
    }
  }

  const rows = 5,
    cols = 6;

  const grid = Array.from({ length: rows }, () =>
    Array.from({ length: cols }, () => null),
  );

  const pos = new Map();
  let t = 0;

  for (let r = 0; r < rows; r++) {
    for (let c = 0; c < cols; c++) {
      if (t < seq.length) {
        grid[r][c] = seq[t];
        pos.set(seq[t], { r, c });
        t++;
      } else {
        grid[r][c] = "·";
      }
    }
  }

  return { grid, pos, rows, cols };
}

function playfairPreparePairs(text, filler = "X") {
  filler = onlyLettersUpper(filler)[0] || "X";
  const s = onlyLettersUpper(text);

  const pairs = [];
  let i = 0;

  while (i < s.length) {
    const a = s[i];
    const b = s[i + 1];

    if (!b) {
      pairs.push([a, filler]);
      i += 1;
    } else if (a === b) {
      pairs.push([a, filler]);
      i += 1;
    } else {
      pairs.push([a, b]);
      i += 2;
    }
  }

  return { pairs, filler };
}

function playfair26Encrypt(text, key, filler, preserve) {
  const { grid, pos, rows, cols } = buildPlayfair26Matrix(key);
  const { pairs } = playfairPreparePairs(text, filler);

  let encLetters = "";
  for (const [a, b] of pairs) {
    const pa = pos.get(a);
    const pb = pos.get(b);
    if (!pa || !pb) continue;

    let ra = pa.r,
      ca = pa.c,
      rb = pb.r,
      cb = pb.c;

    if (ra === rb) {
      ca = (ca + 1) % cols;
      cb = (cb + 1) % cols;
    } else if (ca === cb) {
      ra = (ra + 1) % rows;
      rb = (rb + 1) % rows;
    } else {
      [ca, cb] = [cb, ca];
    }

    encLetters += grid[ra][ca] + grid[rb][cb];
  }

  // Reinsert non-letters (or output letters only)
  let k = 0;
  const up = (text || "").toUpperCase();
  let out = "";

  for (let i = 0; i < up.length; i++) {
    const c = up[i];
    if (/[A-Z]/.test(c)) out += encLetters[k++] || "";
    else out += preserve ? c : "";
  }

  // If preserve is on and text ended but pairs produced more letters, append the overflow
  if (preserve && k < encLetters.length) out += encLetters.slice(k);
  return out;
}

function playfair26Decrypt(text, key, preserve) {
  const { grid, pos, rows, cols } = buildPlayfair26Matrix(key);
  const letters = onlyLettersUpper(text);

  if (letters.length % 2 !== 0) {
    throw new Error(
      "Playfair ciphertext must contain an even number of letters.",
    );
  }

  let decLetters = "";
  for (let i = 0; i < letters.length; i += 2) {
    const a = letters[i];
    const b = letters[i + 1];

    const pa = pos.get(a);
    const pb = pos.get(b);
    if (!pa || !pb) continue;

    let ra = pa.r,
      ca = pa.c,
      rb = pb.r,
      cb = pb.c;

    if (ra === rb) {
      ca = (ca - 1 + cols) % cols;
      cb = (cb - 1 + cols) % cols;
    } else if (ca === cb) {
      ra = (ra - 1 + rows) % rows;
      rb = (rb - 1 + rows) % rows;
    } else {
      [ca, cb] = [cb, ca];
    }

    decLetters += grid[ra][ca] + grid[rb][cb];
  }

  let k = 0;
  const up = (text || "").toUpperCase();
  let out = "";

  for (let i = 0; i < up.length; i++) {
    const c = up[i];
    if (/[A-Z]/.test(c)) out += decLetters[k++] || "";
    else out += preserve ? c : "";
  }

  if (preserve && k < decLetters.length) out += decLetters.slice(k);
  return out;
}

/* ========= Hill Cipher ========= */
function parseHillMatrix(text, n) {
  const nums = (text || "")
    .trim()
    .split(/[\s,;]+/g)
    .filter(Boolean)
    .map((x) => Number(x));

  if (nums.some((x) => !Number.isFinite(x))) {
    throw new Error("Hill key must contain numbers from 0 to 25.");
  }
  if (nums.length !== n * n) {
    throw new Error(
      `For a ${n}×${n} Hill key, you must provide exactly ${n * n} numbers.`,
    );
  }

  const M = [];
  for (let i = 0; i < n; i++) {
    M.push(nums.slice(i * n, (i + 1) * n).map((v) => mod(v, 26)));
  }
  return M;
}

function det2(M) {
  return mod(M[0][0] * M[1][1] - M[0][1] * M[1][0], 26);
}

function det3(M) {
  const a = M[0][0],
    b = M[0][1],
    c = M[0][2];
  const d = M[1][0],
    e = M[1][1],
    f = M[1][2];
  const g = M[2][0],
    h = M[2][1],
    i = M[2][2];
  const det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g);
  return mod(det, 26);
}

function adj2(M) {
  return [
    [M[1][1], mod(-M[0][1], 26)],
    [mod(-M[1][0], 26), M[0][0]],
  ];
}

function minor2(M, r, c) {
  return M.filter((_, ri) => ri !== r).map((row) =>
    row.filter((_, ci) => ci !== c),
  );
}

function adj3(M) {
  const C = Array.from({ length: 3 }, () => Array(3).fill(0));

  for (let r = 0; r < 3; r++) {
    for (let c = 0; c < 3; c++) {
      const m = minor2(M, r, c);
      const d = mod(m[0][0] * m[1][1] - m[0][1] * m[1][0], 26);
      const sign = (r + c) % 2 === 0 ? 1 : -1;
      C[r][c] = mod(sign * d, 26);
    }
  }

  const Adj = Array.from({ length: 3 }, () => Array(3).fill(0));
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) Adj[c][r] = C[r][c];
  return Adj;
}

function matMulVec(M, v) {
  const n = M.length;
  const out = new Array(n).fill(0);

  for (let r = 0; r < n; r++) {
    let s = 0;
    for (let c = 0; c < n; c++) s += M[r][c] * v[c];
    out[r] = mod(s, 26);
  }
  return out;
}

function matInvMod26(M) {
  const n = M.length;
  let det = 0;
  let adj = null;

  if (n === 2) {
    det = det2(M);
    adj = adj2(M);
  } else if (n === 3) {
    det = det3(M);
    adj = adj3(M);
  } else {
    throw new Error("Hill cipher supports only 2×2 or 3×3 matrices.");
  }

  if (gcd(det, 26) !== 1) return null;

  const detInv = modInv(det, 26);
  if (detInv === null) return null;

  const Inv = Array.from({ length: n }, () => Array(n).fill(0));
  for (let r = 0; r < n; r++) {
    for (let c = 0; c < n; c++) {
      Inv[r][c] = mod(detInv * adj[r][c], 26);
    }
  }
  return Inv;
}

function hillEncrypt(text, keyMatrix, preserve) {
  const letters = onlyLettersUpper(text);
  const n = keyMatrix.length;

  const pad = (n - (letters.length % n)) % n;
  const padded = letters + "X".repeat(pad);

  let encLetters = "";
  for (let i = 0; i < padded.length; i += n) {
    const block = padded
      .slice(i, i + n)
      .split("")
      .map(idx);
    encLetters += matMulVec(keyMatrix, block).map(ch).join("");
  }

  let k = 0;
  const up = (text || "").toUpperCase();
  let out = "";

  for (const c of up) {
    if (/[A-Z]/.test(c)) out += encLetters[k++] || "";
    else out += preserve ? c : "";
  }

  if (preserve && k < encLetters.length) out += encLetters.slice(k);
  return out;
}

function hillDecrypt(text, keyMatrix, preserve) {
  const inv = matInvMod26(keyMatrix);
  if (!inv) {
    throw new Error(
      "Hill key is not invertible modulo 26 (determinant has no inverse).",
    );
  }

  const letters = onlyLettersUpper(text);
  const n = keyMatrix.length;

  if (letters.length % n !== 0) {
    throw new Error(
      `Hill ciphertext length must be a multiple of ${n} letters.`,
    );
  }

  let decLetters = "";
  for (let i = 0; i < letters.length; i += n) {
    const block = letters
      .slice(i, i + n)
      .split("")
      .map(idx);
    decLetters += matMulVec(inv, block).map(ch).join("");
  }

  let k = 0;
  const up = (text || "").toUpperCase();
  let out = "";

  for (const c of up) {
    if (/[A-Z]/.test(c)) out += decLetters[k++] || "";
    else out += preserve ? c : "";
  }

  if (preserve && k < decLetters.length) out += decLetters.slice(k);
  return out;
}

/* ========= Enigma (3-rotor) ========= */
const ROTORS = {
  I: { w: "EKMFLGDQVZNTOWYHXUSPAIBRCJ", notch: "Q" },
  II: { w: "AJDKSIRUXBLHWTMCQGZNPYFVOE", notch: "E" },
  III: { w: "BDFHJLCPRTXVZNYEIWGAKMUSQO", notch: "V" },
  IV: { w: "ESOVPZJAYQUIRHXLNFTGKDCMWB", notch: "J" },
  V: { w: "VZBRGITYUPSDNHLXAWMJQOFECK", notch: "Z" },
};

const REFLECTORS = {
  B: "YRUHQSLDPXNGOKMIEBFZCWVJAT",
  C: "FVPJIAOYEDRZXWGCTKUQSBNMHL",
};

function makePlugboard(pairsText) {
  const pairs = (pairsText || "")
    .toUpperCase()
    .trim()
    .split(/\s+/)
    .filter(Boolean);

  const map = new Map(A.split("").map((c) => [c, c]));

  for (const p of pairs) {
    if (p.length !== 2 || !/[A-Z]{2}/.test(p)) {
      throw new Error("Plugboard format must be letter pairs, e.g., AB CD EF.");
    }
    const a = p[0];
    const b = p[1];

    if (a === b)
      throw new Error("Plugboard pairs cannot use the same letter twice.");
    if (map.get(a) !== a || map.get(b) !== b) {
      throw new Error("A letter cannot be used in multiple plugboard pairs.");
    }

    map.set(a, b);
    map.set(b, a);
  }

  return (c) => map.get(c) || c;
}

function rotorForward(c, rotorW, offset, ring) {
  const x = mod(idx(c) + offset - ring, 26);
  const y = idx(rotorW[x]);
  return ch(mod(y - offset + ring, 26));
}

function rotorBackward(c, rotorW, offset, ring) {
  const x = mod(idx(c) + offset - ring, 26);
  const pos = rotorW.indexOf(ch(x));
  return ch(mod(pos - offset + ring, 26));
}

function enigmaProcess(text, settings, preserve) {
  const { L, M, R, ref, ring, pos, plugPairs } = settings;

  const rotorL = ROTORS[L];
  const rotorM = ROTORS[M];
  const rotorR = ROTORS[R];

  if (!rotorL || !rotorM || !rotorR)
    throw new Error("Invalid rotor selection.");

  const reflector = REFLECTORS[ref];
  if (!reflector) throw new Error("Invalid reflector selection.");

  const ringUp = onlyLettersUpper(ring).padEnd(3, "A").slice(0, 3);
  const posUp = onlyLettersUpper(pos).padEnd(3, "A").slice(0, 3);

  const ringL = idx(ringUp[0]);
  const ringM = idx(ringUp[1]);
  const ringR = idx(ringUp[2]);

  let offL = idx(posUp[0]);
  let offM = idx(posUp[1]);
  let offR = idx(posUp[2]);

  const plug = makePlugboard(plugPairs);

  function atNotch(rotor, off) {
    return ch(off) === rotor.notch;
  }

  function step() {
    const midAtNotch = atNotch(rotorM, offM);
    const rightAtNotch = atNotch(rotorR, offR);

    if (midAtNotch) offL = mod(offL + 1, 26);
    if (rightAtNotch || midAtNotch) offM = mod(offM + 1, 26);
    offR = mod(offR + 1, 26);
  }

  function reflect(c) {
    return reflector[idx(c)];
  }

  const up = (text || "").toUpperCase();
  let out = "";

  for (const raw of up) {
    if (/[A-Z]/.test(raw)) {
      step();
      let c = plug(raw);

      c = rotorForward(c, rotorR.w, offR, ringR);
      c = rotorForward(c, rotorM.w, offM, ringM);
      c = rotorForward(c, rotorL.w, offL, ringL);

      c = reflect(c);

      c = rotorBackward(c, rotorL.w, offL, ringL);
      c = rotorBackward(c, rotorM.w, offM, ringM);
      c = rotorBackward(c, rotorR.w, offR, ringR);

      c = plug(c);
      out += c;
    } else {
      out += preserve ? raw : "";
    }
  }

  return out;
}

/* ========= UI Wiring ========= */
const el = (id) => document.getElementById(id);

const cipherSel = el("cipher");
const btnRun = el("btnRun");
const msgBox = el("msg");
const logBox = el("log");
const inputText = el("inputText");
const outputText = el("outputText");
const keepNonLetters = el("keepNonLetters");

let mode = "encrypt";

/* Mode toggle */
document.querySelectorAll(".seg-btn").forEach((b) => {
  b.addEventListener("click", () => {
    document.querySelectorAll(".seg-btn").forEach((x) => {
      x.classList.remove("active");
      x.setAttribute("aria-selected", "false");
    });

    b.classList.add("active");
    b.setAttribute("aria-selected", "true");
    mode = b.dataset.mode;

    // Enigma uses the same process for encrypt/decrypt; lock UI to Encrypt
    if (cipherSel.value === "enigma") {
      mode = "encrypt";
      const segs = document.querySelectorAll(".seg-btn");
      segs[0].classList.add("active");
      segs[0].setAttribute("aria-selected", "true");
      segs[1].classList.remove("active");
      segs[1].setAttribute("aria-selected", "false");
    }
  });
});

function showMsg(text, isErr = false) {
  msgBox.textContent = text;
  msgBox.classList.toggle("hidden", !text);
  msgBox.classList.toggle("err", !!isErr);
}

function setLog(text) {
  logBox.textContent = text || "";
}

function showAlgo(algo) {
  document.querySelectorAll(".algo").forEach((x) => {
    x.classList.toggle("hidden", x.dataset.algo !== algo);
  });
}

/* Cipher change */
cipherSel.addEventListener("change", () => {
  showAlgo(cipherSel.value);
  showMsg("");
  setLog("");

  if (cipherSel.value === "enigma") {
    mode = "encrypt";
    const segs = document.querySelectorAll(".seg-btn");
    segs[0].classList.add("active");
    segs[0].setAttribute("aria-selected", "true");
    segs[1].classList.remove("active");
    segs[1].setAttribute("aria-selected", "false");
  }
});

/* Clear */
el("btnClear").addEventListener("click", () => {
  inputText.value = "";
  outputText.value = "";
  showMsg("");
  setLog("");
});

/* Swap */
el("btnSwap").addEventListener("click", () => {
  const a = inputText.value;
  inputText.value = outputText.value;
  outputText.value = a;
});

/* Copy */
el("btnCopy").addEventListener("click", async () => {
  try {
    await navigator.clipboard.writeText(outputText.value || "");
    showMsg("Copied.");
    setTimeout(() => showMsg(""), 900);
  } catch {
    showMsg("Copy failed. Please copy manually.", true);
  }
});

/* Show Playfair matrix */
el("btnShowPF").addEventListener("click", () => {
  const pre = el("pfMatrix");
  pre.classList.toggle("hidden");

  if (!pre.classList.contains("hidden")) {
    const { grid } = buildPlayfair26Matrix(el("pfKey").value);
    pre.textContent = grid.map((r) => r.join(" ")).join("\n");
  }
});

function run() {
  showMsg("");
  setLog("");

  const preserve = keepNonLetters.checked;
  const algo = cipherSel.value;
  const text = inputText.value || "";

  try {
    let out = "";
    let log = "";

    if (algo === "vigenere") {
      const key = el("vigKey").value;
      out =
        mode === "encrypt"
          ? vigenereEncrypt(text, key, preserve)
          : vigenereDecrypt(text, key, preserve);

      log = `Vigenere (${mode})\nKey: ${onlyLettersUpper(key)}\nPreserve non-letters: ${preserve}`;
    } else if (algo === "affine") {
      const a = el("affA").value;
      const b = el("affB").value;

      out =
        mode === "encrypt"
          ? affineEncrypt(text, a, b, preserve)
          : affineDecrypt(text, a, b, preserve);

      log = `Affine (${mode})\na=${a}, b=${b}\nPreserve non-letters: ${preserve}`;
    } else if (algo === "playfair26") {
      const key = el("pfKey").value;
      const filler = el("pfFiller").value;

      out =
        mode === "encrypt"
          ? playfair26Encrypt(text, key, filler, preserve)
          : playfair26Decrypt(text, key, preserve);

      const { grid } = buildPlayfair26Matrix(key);
      log =
        `Playfair (26) (${mode})\n` +
        `Key: ${cleanKeyLetters(key)}\n` +
        `Filler: ${onlyLettersUpper(filler)[0] || "X"}\n` +
        `Matrix (5×6):\n${grid.map((r) => r.join(" ")).join("\n")}`;
    } else if (algo === "hill") {
      const n = Number(el("hillSize").value);
      const keyM = parseHillMatrix(el("hillKey").value, n);

      out =
        mode === "encrypt"
          ? hillEncrypt(text, keyM, preserve)
          : hillDecrypt(text, keyM, preserve);

      const inv = matInvMod26(keyM);
      log =
        `Hill (${mode})\n` +
        `Matrix (${n}×${n}):\n${keyM.map((r) => r.join(" ")).join("\n")}\n` +
        `Invertible: ${!!inv}\n` +
        `Preserve non-letters: ${preserve}`;
    } else if (algo === "enigma") {
      const settings = {
        L: el("rotorL").value,
        M: el("rotorM").value,
        R: el("rotorR").value,
        ref: el("reflector").value,
        ring: el("ring").value,
        pos: el("pos").value,
        plugPairs: el("plug").value,
      };

      out = enigmaProcess(text, settings, preserve);

      const ringNorm = onlyLettersUpper(settings.ring)
        .padEnd(3, "A")
        .slice(0, 3);
      const posNorm = onlyLettersUpper(settings.pos).padEnd(3, "A").slice(0, 3);

      log =
        `Enigma\n` +
        `Rotors: ${settings.L}-${settings.M}-${settings.R}\n` +
        `Reflector: ${settings.ref}\n` +
        `Ring: ${ringNorm}\n` +
        `Start: ${posNorm}\n` +
        `Plugboard: ${settings.plugPairs || "(none)"}\n` +
        `Preserve non-letters: ${preserve}`;
    } else {
      throw new Error("Unknown cipher selected.");
    }

    outputText.value = out;
    setLog(log);

    showMsg("Done.");
    setTimeout(() => showMsg(""), 800);
  } catch (err) {
    outputText.value = "";
    showMsg(err?.message || String(err), true);
  }
}

/* Run */
btnRun.addEventListener("click", run);

/* Ctrl/⌘ + Enter */
document.addEventListener("keydown", (e) => {
  if ((e.ctrlKey || e.metaKey) && e.key === "Enter") run();
});

/* Init */
showAlgo(cipherSel.value);
