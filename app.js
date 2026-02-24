/* ========= Utils ========= */
var A = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";

function mod(n, m) {
  return ((n % m) + m) % m;
}

function onlyLettersUpper(s) {
  return (s || "").toUpperCase().replace(/[^A-Z]/g, "");
}

function cleanKeyLetters(s) {
  var up = onlyLettersUpper(s);
  var seen = {};
  var out = "";
  for (var i = 0; i < up.length; i++) {
    var c = up[i];
    if (!seen[c]) {
      seen[c] = true;
      out += c;
    }
  }
  return out;
}

function gcd(a, b) {
  while (b) {
    var t = a % b;
    a = b;
    b = t;
  }
  return Math.abs(a);
}

function egcd(a, b) {
  var old_r = a,
    r = b;
  var old_s = 1,
    s = 0;
  var old_t = 0,
    t = 1;

  while (r !== 0) {
    var q = Math.floor(old_r / r);
    var tmp;

    tmp = r;
    r = old_r - q * r;
    old_r = tmp;

    tmp = s;
    s = old_s - q * s;
    old_s = tmp;

    tmp = t;
    t = old_t - q * t;
    old_t = tmp;
  }
  return { g: old_r, x: old_s, y: old_t };
}

function modInv(a, m) {
  var res = egcd(mod(a, m), m);
  if (res.g !== 1) return null;
  return mod(res.x, m);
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
function mapLettersPreserve(text, fn, preserveNonLetters) {
  if (preserveNonLetters === undefined) preserveNonLetters = true;

  var up = (text || "").toUpperCase();
  var letters = up.replace(/[^A-Z]/g, "");
  var out = "";
  var j = 0;

  for (var i = 0; i < up.length; i++) {
    var c = up[i];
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
    function (c, j) {
      var k = idx(key[j % key.length]);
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
    function (c, j) {
      var k = idx(key[j % key.length]);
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
    function (c) {
      var x = idx(c);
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

  var ainv = modInv(a, 26);
  if (ainv === null) throw new Error("Parameter 'a' has no inverse modulo 26.");

  return mapLettersPreserve(
    text,
    function (c) {
      var y = idx(c);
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
  var k = cleanKeyLetters(key);
  var seen = {};
  var seq = [];

  for (var i = 0; i < k.length; i++) {
    var c = k[i];
    if (!seen[c]) {
      seen[c] = true;
      seq.push(c);
    }
  }

  for (var j = 0; j < A.length; j++) {
    var c2 = A[j];
    if (!seen[c2]) {
      seen[c2] = true;
      seq.push(c2);
    }
  }

  var rows = 5,
    cols = 6;

  var grid = [];
  for (var r = 0; r < rows; r++) {
    var row = [];
    for (var c3 = 0; c3 < cols; c3++) row.push(null);
    grid.push(row);
  }

  var pos = new Map();
  var t = 0;

  for (var rr = 0; rr < rows; rr++) {
    for (var cc = 0; cc < cols; cc++) {
      if (t < seq.length) {
        grid[rr][cc] = seq[t];
        pos.set(seq[t], { r: rr, c: cc });
        t++;
      } else {
        grid[rr][cc] = "·";
      }
    }
  }

  return { grid: grid, pos: pos, rows: rows, cols: cols };
}

function playfairPreparePairs(text, filler) {
  filler = onlyLettersUpper(filler)[0] || "X";
  var s = onlyLettersUpper(text);

  var pairs = [];
  var i = 0;

  while (i < s.length) {
    var a = s[i];
    var b = s[i + 1];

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

  return { pairs: pairs, filler: filler };
}

function playfair26Encrypt(text, key, filler, preserve) {
  var built = buildPlayfair26Matrix(key);
  var grid = built.grid,
    pos = built.pos,
    rows = built.rows,
    cols = built.cols;

  var prep = playfairPreparePairs(text, filler);
  var pairs = prep.pairs;

  var encLetters = "";
  for (var i = 0; i < pairs.length; i++) {
    var a = pairs[i][0];
    var b = pairs[i][1];

    var pa = pos.get(a);
    var pb = pos.get(b);
    if (!pa || !pb) continue;

    var ra = pa.r,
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
      var tmp = ca;
      ca = cb;
      cb = tmp;
    }

    encLetters += grid[ra][ca] + grid[rb][cb];
  }

  var up = (text || "").toUpperCase();
  var out = "";
  var k = 0;

  for (var j = 0; j < up.length; j++) {
    var raw = up[j];
    if (/[A-Z]/.test(raw)) out += encLetters[k++] || "";
    else out += preserve ? raw : "";
  }

  if (preserve && k < encLetters.length) out += encLetters.slice(k);
  return out;
}

function playfair26Decrypt(text, key, preserve) {
  var built = buildPlayfair26Matrix(key);
  var grid = built.grid,
    pos = built.pos,
    rows = built.rows,
    cols = built.cols;

  var letters = onlyLettersUpper(text);
  if (letters.length % 2 !== 0) {
    throw new Error(
      "Playfair ciphertext must contain an even number of letters.",
    );
  }

  var decLetters = "";
  for (var i = 0; i < letters.length; i += 2) {
    var a = letters[i];
    var b = letters[i + 1];

    var pa = pos.get(a);
    var pb = pos.get(b);
    if (!pa || !pb) continue;

    var ra = pa.r,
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
      var tmp = ca;
      ca = cb;
      cb = tmp;
    }

    decLetters += grid[ra][ca] + grid[rb][cb];
  }

  var up = (text || "").toUpperCase();
  var out = "";
  var k = 0;

  for (var j = 0; j < up.length; j++) {
    var raw = up[j];
    if (/[A-Z]/.test(raw)) out += decLetters[k++] || "";
    else out += preserve ? raw : "";
  }

  if (preserve && k < decLetters.length) out += decLetters.slice(k);
  return out;
}

/* ========= Hill Cipher ========= */
function parseHillMatrix(text, n) {
  var nums = (text || "")
    .trim()
    .split(/[\s,;]+/g)
    .filter(Boolean)
    .map(function (x) {
      return Number(x);
    });

  for (var i = 0; i < nums.length; i++) {
    if (!Number.isFinite(nums[i]))
      throw new Error("Hill key must contain numbers from 0 to 25.");
  }

  if (nums.length !== n * n) {
    throw new Error(
      "For a " +
        n +
        "×" +
        n +
        " Hill key, you must provide exactly " +
        n * n +
        " numbers.",
    );
  }

  var M = [];
  for (var r = 0; r < n; r++) {
    var row = nums.slice(r * n, (r + 1) * n).map(function (v) {
      return mod(v, 26);
    });
    M.push(row);
  }
  return M;
}

function det2(M) {
  return mod(M[0][0] * M[1][1] - M[0][1] * M[1][0], 26);
}

function det3(M) {
  var a = M[0][0],
    b = M[0][1],
    c = M[0][2];
  var d = M[1][0],
    e = M[1][1],
    f = M[1][2];
  var g = M[2][0],
    h = M[2][1],
    i = M[2][2];
  var det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g);
  return mod(det, 26);
}

function adj2(M) {
  return [
    [M[1][1], mod(-M[0][1], 26)],
    [mod(-M[1][0], 26), M[0][0]],
  ];
}

function minor2(M, r, c) {
  var out = [];
  for (var i = 0; i < M.length; i++) {
    if (i === r) continue;
    var row = [];
    for (var j = 0; j < M.length; j++) {
      if (j === c) continue;
      row.push(M[i][j]);
    }
    out.push(row);
  }
  return out;
}

function adj3(M) {
  var C = [
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
  ];

  for (var r = 0; r < 3; r++) {
    for (var c = 0; c < 3; c++) {
      var m = minor2(M, r, c);
      var d = mod(m[0][0] * m[1][1] - m[0][1] * m[1][0], 26);
      var sign = (r + c) % 2 === 0 ? 1 : -1;
      C[r][c] = mod(sign * d, 26);
    }
  }

  var Adj = [
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
  ];
  for (var rr = 0; rr < 3; rr++) {
    for (var cc = 0; cc < 3; cc++) {
      Adj[cc][rr] = C[rr][cc];
    }
  }
  return Adj;
}

function matMulVec(M, v) {
  var n = M.length;
  var out = new Array(n).fill(0);

  for (var r = 0; r < n; r++) {
    var s = 0;
    for (var c = 0; c < n; c++) s += M[r][c] * v[c];
    out[r] = mod(s, 26);
  }
  return out;
}

function matInvMod26(M) {
  var n = M.length;
  var det = 0;
  var adj = null;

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

  var detInv = modInv(det, 26);
  if (detInv === null) return null;

  var Inv = [];
  for (var r = 0; r < n; r++) {
    var row = [];
    for (var c = 0; c < n; c++) {
      row.push(mod(detInv * adj[r][c], 26));
    }
    Inv.push(row);
  }
  return Inv;
}

function hillEncrypt(text, keyMatrix, preserve) {
  var letters = onlyLettersUpper(text);
  var n = keyMatrix.length;

  var pad = (n - (letters.length % n)) % n;
  var padded = letters + "X".repeat(pad);

  var encLetters = "";
  for (var i = 0; i < padded.length; i += n) {
    var block = padded
      .slice(i, i + n)
      .split("")
      .map(idx);
    var enc = matMulVec(keyMatrix, block).map(ch).join("");
    encLetters += enc;
  }

  var up = (text || "").toUpperCase();
  var out = "";
  var k = 0;

  for (var j = 0; j < up.length; j++) {
    var raw = up[j];
    if (/[A-Z]/.test(raw)) out += encLetters[k++] || "";
    else out += preserve ? raw : "";
  }

  if (preserve && k < encLetters.length) out += encLetters.slice(k);
  return out;
}

function hillDecrypt(text, keyMatrix, preserve) {
  var inv = matInvMod26(keyMatrix);
  if (!inv) {
    throw new Error(
      "Hill key is not invertible modulo 26 (determinant has no inverse).",
    );
  }

  var letters = onlyLettersUpper(text);
  var n = keyMatrix.length;

  if (letters.length % n !== 0) {
    throw new Error(
      "Hill ciphertext length must be a multiple of " + n + " letters.",
    );
  }

  var decLetters = "";
  for (var i = 0; i < letters.length; i += n) {
    var block = letters
      .slice(i, i + n)
      .split("")
      .map(idx);
    decLetters += matMulVec(inv, block).map(ch).join("");
  }

  var up = (text || "").toUpperCase();
  var out = "";
  var k = 0;

  for (var j = 0; j < up.length; j++) {
    var raw = up[j];
    if (/[A-Z]/.test(raw)) out += decLetters[k++] || "";
    else out += preserve ? raw : "";
  }

  if (preserve && k < decLetters.length) out += decLetters.slice(k);
  return out;
}

/* ========= Enigma (3-rotor) ========= */
var ROTORS = {
  I: { w: "EKMFLGDQVZNTOWYHXUSPAIBRCJ", notch: "Q" },
  II: { w: "AJDKSIRUXBLHWTMCQGZNPYFVOE", notch: "E" },
  III: { w: "BDFHJLCPRTXVZNYEIWGAKMUSQO", notch: "V" },
  IV: { w: "ESOVPZJAYQUIRHXLNFTGKDCMWB", notch: "J" },
  V: { w: "VZBRGITYUPSDNHLXAWMJQOFECK", notch: "Z" },
};

var REFLECTORS = {
  B: "YRUHQSLDPXNGOKMIEBFZCWVJAT",
  C: "FVPJIAOYEDRZXWGCTKUQSBNMHL",
};

function makePlugboard(pairsText) {
  var pairs = (pairsText || "")
    .toUpperCase()
    .trim()
    .split(/\s+/)
    .filter(Boolean);

  var map = new Map(
    A.split("").map(function (c) {
      return [c, c];
    }),
  );

  for (var i = 0; i < pairs.length; i++) {
    var p = pairs[i];
    if (p.length !== 2 || !/[A-Z]{2}/.test(p)) {
      throw new Error("Plugboard format must be letter pairs, e.g., AB CD EF.");
    }
    var a = p[0];
    var b = p[1];

    if (a === b)
      throw new Error("Plugboard pairs cannot use the same letter twice.");
    if (map.get(a) !== a || map.get(b) !== b) {
      throw new Error("A letter cannot be used in multiple plugboard pairs.");
    }

    map.set(a, b);
    map.set(b, a);
  }

  return function (c) {
    return map.get(c) || c;
  };
}

function rotorForward(c, rotorW, offset, ring) {
  var x = mod(idx(c) + offset - ring, 26);
  var y = idx(rotorW[x]);
  return ch(mod(y - offset + ring, 26));
}

function rotorBackward(c, rotorW, offset, ring) {
  var x = mod(idx(c) + offset - ring, 26);
  var pos = rotorW.indexOf(ch(x));
  return ch(mod(pos - offset + ring, 26));
}

function enigmaProcess(text, settings, preserve) {
  var L = settings.L,
    M = settings.M,
    R = settings.R,
    ref = settings.ref,
    ring = settings.ring,
    pos = settings.pos,
    plugPairs = settings.plugPairs;

  var rotorL = ROTORS[L];
  var rotorM = ROTORS[M];
  var rotorR = ROTORS[R];

  if (!rotorL || !rotorM || !rotorR)
    throw new Error("Invalid rotor selection.");

  var reflector = REFLECTORS[ref];
  if (!reflector) throw new Error("Invalid reflector selection.");

  var ringUp = onlyLettersUpper(ring).padEnd(3, "A").slice(0, 3);
  var posUp = onlyLettersUpper(pos).padEnd(3, "A").slice(0, 3);

  var ringL = idx(ringUp[0]);
  var ringM = idx(ringUp[1]);
  var ringR = idx(ringUp[2]);

  var offL = idx(posUp[0]);
  var offM = idx(posUp[1]);
  var offR = idx(posUp[2]);

  var plug = makePlugboard(plugPairs);

  function atNotch(rotor, off) {
    return ch(off) === rotor.notch;
  }

  function step() {
    var midAtNotch = atNotch(rotorM, offM);
    var rightAtNotch = atNotch(rotorR, offR);

    if (midAtNotch) offL = mod(offL + 1, 26);
    if (rightAtNotch || midAtNotch) offM = mod(offM + 1, 26);
    offR = mod(offR + 1, 26);
  }

  function reflect(c) {
    return reflector[idx(c)];
  }

  var up = (text || "").toUpperCase();
  var out = "";

  for (var i = 0; i < up.length; i++) {
    var raw = up[i];
    if (/[A-Z]/.test(raw)) {
      step();
      var c = plug(raw);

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
function el(id) {
  return document.getElementById(id);
}

document.addEventListener("DOMContentLoaded", function () {
  var cipherSel = el("cipher");
  var btnRun = el("btnRun");
  var msgBox = el("msg");
  var logBox = el("log");
  var inputText = el("inputText");
  var outputText = el("outputText");
  var keepNonLetters = el("keepNonLetters");

  var mode = "encrypt";

  function showMsg(text, isErr) {
    if (!msgBox) return;
    msgBox.textContent = text || "";
    msgBox.classList.toggle("hidden", !text);
    msgBox.classList.toggle("err", !!isErr);
  }

  function setLog(text) {
    if (!logBox) return;
    logBox.textContent = text || "";
  }

  function showAlgo(algo) {
    var nodes = document.querySelectorAll(".algo");
    for (var i = 0; i < nodes.length; i++) {
      var x = nodes[i];
      x.classList.toggle("hidden", x.dataset.algo !== algo);
    }
  }

  /* Mode toggle */
  var segs = document.querySelectorAll(".seg-btn");
  for (var i = 0; i < segs.length; i++) {
    (function (b) {
      b.addEventListener("click", function () {
        for (var j = 0; j < segs.length; j++) {
          segs[j].classList.remove("active");
          segs[j].setAttribute("aria-selected", "false");
        }

        b.classList.add("active");
        b.setAttribute("aria-selected", "true");
        mode = b.dataset.mode;

        if (cipherSel.value === "enigma") {
          mode = "encrypt";
          segs[0].classList.add("active");
          segs[0].setAttribute("aria-selected", "true");
          segs[1].classList.remove("active");
          segs[1].setAttribute("aria-selected", "false");
        }
      });
    })(segs[i]);
  }

  /* Cipher change */
  cipherSel.addEventListener("change", function () {
    showAlgo(cipherSel.value);
    showMsg("");
    setLog("");

    if (cipherSel.value === "enigma") {
      mode = "encrypt";
      segs[0].classList.add("active");
      segs[0].setAttribute("aria-selected", "true");
      segs[1].classList.remove("active");
      segs[1].setAttribute("aria-selected", "false");
    }
  });

  /* Clear */
  el("btnClear").addEventListener("click", function () {
    inputText.value = "";
    outputText.value = "";
    showMsg("");
    setLog("");
  });

  /* Swap */
  el("btnSwap").addEventListener("click", function () {
    var a = inputText.value;
    inputText.value = outputText.value;
    outputText.value = a;
  });

  /* Copy */
  el("btnCopy").addEventListener("click", function () {
    navigator.clipboard
      .writeText(outputText.value || "")
      .then(function () {
        showMsg("Copied.");
        setTimeout(function () {
          showMsg("");
        }, 900);
      })
      .catch(function () {
        showMsg("Copy failed. Please copy manually.", true);
      });
  });

  /* Show Playfair matrix */
  el("btnShowPF").addEventListener("click", function () {
    var pre = el("pfMatrix");
    pre.classList.toggle("hidden");

    if (!pre.classList.contains("hidden")) {
      var built = buildPlayfair26Matrix(el("pfKey").value);
      var grid = built.grid;
      pre.textContent = grid
        .map(function (r) {
          return r.join(" ");
        })
        .join("\n");
    }
  });

  function run() {
    showMsg("");
    setLog("");

    var preserve = keepNonLetters.checked;
    var algo = cipherSel.value;
    var text = inputText.value || "";

    try {
      var out = "";
      var log = "";

      if (algo === "vigenere") {
        var key = el("vigKey").value;
        out =
          mode === "encrypt"
            ? vigenereEncrypt(text, key, preserve)
            : vigenereDecrypt(text, key, preserve);

        log =
          "Vigenere (" +
          mode +
          ")\nKey: " +
          onlyLettersUpper(key) +
          "\nPreserve non-letters: " +
          preserve;
      } else if (algo === "affine") {
        var a = el("affA").value;
        var b = el("affB").value;

        out =
          mode === "encrypt"
            ? affineEncrypt(text, a, b, preserve)
            : affineDecrypt(text, a, b, preserve);

        log =
          "Affine (" +
          mode +
          ")\na=" +
          a +
          ", b=" +
          b +
          "\nPreserve non-letters: " +
          preserve;
      } else if (algo === "playfair26") {
        var pfKey = el("pfKey").value;
        var filler = el("pfFiller").value;

        out =
          mode === "encrypt"
            ? playfair26Encrypt(text, pfKey, filler, preserve)
            : playfair26Decrypt(text, pfKey, preserve);

        var grid2 = buildPlayfair26Matrix(pfKey).grid;
        log =
          "Playfair (26) (" +
          mode +
          ")\n" +
          "Key: " +
          cleanKeyLetters(pfKey) +
          "\n" +
          "Filler: " +
          (onlyLettersUpper(filler)[0] || "X") +
          "\n" +
          "Matrix (5×6):\n" +
          grid2
            .map(function (r) {
              return r.join(" ");
            })
            .join("\n");
      } else if (algo === "hill") {
        var n = Number(el("hillSize").value);
        var keyM = parseHillMatrix(el("hillKey").value, n);

        out =
          mode === "encrypt"
            ? hillEncrypt(text, keyM, preserve)
            : hillDecrypt(text, keyM, preserve);

        var inv = matInvMod26(keyM);
        log =
          "Hill (" +
          mode +
          ")\n" +
          "Matrix (" +
          n +
          "×" +
          n +
          "):\n" +
          keyM
            .map(function (r) {
              return r.join(" ");
            })
            .join("\n") +
          "\nInvertible: " +
          !!inv +
          "\nPreserve non-letters: " +
          preserve;
      } else if (algo === "enigma") {
        var settings = {
          L: el("rotorL").value,
          M: el("rotorM").value,
          R: el("rotorR").value,
          ref: el("reflector").value,
          ring: el("ring").value,
          pos: el("pos").value,
          plugPairs: el("plug").value,
        };

        out = enigmaProcess(text, settings, preserve);

        var ringNorm = onlyLettersUpper(settings.ring)
          .padEnd(3, "A")
          .slice(0, 3);
        var posNorm = onlyLettersUpper(settings.pos).padEnd(3, "A").slice(0, 3);

        log =
          "Enigma\n" +
          "Rotors: " +
          settings.L +
          "-" +
          settings.M +
          "-" +
          settings.R +
          "\n" +
          "Reflector: " +
          settings.ref +
          "\n" +
          "Ring: " +
          ringNorm +
          "\n" +
          "Start: " +
          posNorm +
          "\n" +
          "Plugboard: " +
          (settings.plugPairs || "(none)") +
          "\n" +
          "Preserve non-letters: " +
          preserve;
      } else {
        throw new Error("Unknown cipher selected.");
      }

      outputText.value = out;
      setLog(log);

      showMsg("Done.");
      setTimeout(function () {
        showMsg("");
      }, 800);
    } catch (err) {
      outputText.value = "";
      var msg = err && err.message ? err.message : String(err);
      showMsg(msg, true);
    }
  }

  /* Run */
  btnRun.addEventListener("click", run);

  /* Ctrl/⌘ + Enter */
  document.addEventListener("keydown", function (e) {
    if ((e.ctrlKey || e.metaKey) && e.key === "Enter") run();
  });

  /* Init */
  showAlgo(cipherSel.value);
});
