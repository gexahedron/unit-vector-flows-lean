/* Data-only recovery of the reviewed 458fa3e7 verifier's log protocol.
 * No Node, imports, network, filesystem, crypto, TextDecoder or atob needed.
 * Evaluate this reviewed helper, then call PhaseArtifactLog0b33.recover(...).
 * Never evaluate recovered log/document contents.
 */
const PhaseArtifactLog0b33 = (() => {
  "use strict";
  const VERSION = "phase-artifact-log-recovery-0b33/v1";
  const VERIFIER_SHA256 = "03fcc6f934aaf931242e3b2fe392b6f54418ffc31e370485f8bf55877de9e559";
  const REPO = "gexahedron/unit-vector-flows-lean";
  const PRODUCER_BRANCH = "codex/continuation-phase-equation-integration-0b33";
  const VERIFIER_REF = "refs/heads/codex/continuation-phase-artifact-verify-0b33";
  const WORKFLOW = ".github/workflows/continuation-equation-phase-integration-check-0b33.yml";
  const PREFIX = "blueprint/evidence/continuation-physical-phase-20261209-0b33/";
  const INVENTORY = "source/" + PREFIX + "integration-main-0909d32d-generic/inventory.json";
  const AUDIT = "JainFirst.Unconditional.ContinuationPhysicalPhase.EquationIntegrationAudit";
  const STREAMS = Object.freeze([
    "manifest.json", "run/plan.json", "run/summary.json", "run/strict-results.json",
    "run/strict-inherited.json", "validation/equation-phase-integration-scope.json",
    "validation/equation-phase-integration-audit-transcript.json", INVENTORY,
    "run/logs/" + AUDIT + ".log", "verification/producer-source-graph.json"
  ]);
  const ENV_KEYS = Object.freeze([
    "GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA",
    "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME"
  ]);
  const PIN_KEYS = Object.freeze([
    "schema", "run_id", "run_attempt", "job_id", "source_commit", "source_tree",
    "workflow_sha", "event", "artifact_id", "artifact_zip_bytes",
    "artifact_zip_sha256", "evidence_tar_sha256"
  ]);
  const HEX40 = /^[0-9a-f]{40}$/;
  const HEX64 = /^[0-9a-f]{64}$/;
  const MAX_STREAM = 192 * 1024 * 1024;
  const MAX_TOTAL = 256 * 1024 * 1024;
  const ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const fail = message => { throw new Error("Phase artifact log: " + message); };
  const check = (value, message) => { if (!value) fail(message); };
  const integer = value => Number.isSafeInteger(value) && value >= 0;
  const exactKeys = (value, keys, label) => {
    check(value !== null && typeof value === "object" && !Array.isArray(value), label + " must be an object");
    const actual = Object.keys(value).sort();
    const expected = Array.from(keys).sort();
    check(actual.length === expected.length && actual.every((key, i) => key === expected[i]),
          label + " keys differ");
  };
  const asBytes = value => {
    check(value instanceof Uint8Array, "Expected Uint8Array bytes");
    return value;
  };

  function utf8Encode(text) {
    check(typeof text === "string", "UTF-8 input must be a string");
    const out = [];
    for (let i = 0; i < text.length; i++) {
      let cp = text.charCodeAt(i);
      if (cp >= 0xd800 && cp <= 0xdbff) {
        check(i + 1 < text.length, "Unpaired UTF-16 high surrogate");
        const low = text.charCodeAt(++i);
        check(low >= 0xdc00 && low <= 0xdfff, "Unpaired UTF-16 high surrogate");
        cp = 0x10000 + ((cp - 0xd800) << 10) + low - 0xdc00;
      } else {
        check(cp < 0xdc00 || cp > 0xdfff, "Unpaired UTF-16 low surrogate");
      }
      if (cp <= 0x7f) out.push(cp);
      else if (cp <= 0x7ff) out.push(0xc0 | (cp >>> 6), 0x80 | (cp & 63));
      else if (cp <= 0xffff) out.push(0xe0 | (cp >>> 12), 0x80 | ((cp >>> 6) & 63), 0x80 | (cp & 63));
      else out.push(0xf0 | (cp >>> 18), 0x80 | ((cp >>> 12) & 63),
                    0x80 | ((cp >>> 6) & 63), 0x80 | (cp & 63));
    }
    return new Uint8Array(out);
  }

  function utf8Decode(input) {
    const bytes = asBytes(input), parts = [];
    let chars = [];
    for (let i = 0; i < bytes.length;) {
      const lead = bytes[i++];
      let cp, count, minimum;
      if (lead <= 0x7f) { cp = lead; count = 0; minimum = 0; }
      else if (lead >= 0xc2 && lead <= 0xdf) { cp = lead & 31; count = 1; minimum = 0x80; }
      else if (lead >= 0xe0 && lead <= 0xef) { cp = lead & 15; count = 2; minimum = 0x800; }
      else if (lead >= 0xf0 && lead <= 0xf4) { cp = lead & 7; count = 3; minimum = 0x10000; }
      else fail("Invalid UTF-8 leading byte");
      check(i + count <= bytes.length, "Truncated UTF-8 sequence");
      for (let k = 0; k < count; k++) {
        const next = bytes[i++];
        check((next & 0xc0) === 0x80, "Invalid UTF-8 continuation byte");
        cp = (cp << 6) | (next & 63);
      }
      check(cp >= minimum && cp <= 0x10ffff && !(cp >= 0xd800 && cp <= 0xdfff),
            "Overlong, surrogate or out-of-range UTF-8 sequence");
      if (cp <= 0xffff) chars.push(cp);
      else { cp -= 0x10000; chars.push(0xd800 | (cp >>> 10), 0xdc00 | (cp & 1023)); }
      if (chars.length >= 4096) { parts.push(String.fromCharCode(...chars)); chars = []; }
    }
    if (chars.length) parts.push(String.fromCharCode(...chars));
    return parts.join("");
  }

  function base64Encode(input) {
    const bytes = asBytes(input), parts = [];
    let out = "";
    for (let i = 0; i < bytes.length; i += 3) {
      const a = bytes[i], b = i + 1 < bytes.length ? bytes[i + 1] : 0;
      const c = i + 2 < bytes.length ? bytes[i + 2] : 0;
      out += ALPHABET[a >>> 2] + ALPHABET[((a & 3) << 4) | (b >>> 4)]
        + (i + 1 < bytes.length ? ALPHABET[((b & 15) << 2) | (c >>> 6)] : "=")
        + (i + 2 < bytes.length ? ALPHABET[c & 63] : "=");
      if (out.length >= 8192) { parts.push(out); out = ""; }
    }
    parts.push(out);
    return parts.join("");
  }

  function base64Decode(text) {
    check(typeof text === "string" && text.length % 4 === 0
          && /^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(text),
          "Invalid or noncanonical Base64");
    const padding = text.endsWith("==") ? 2 : text.endsWith("=") ? 1 : 0;
    const bytes = new Uint8Array(text.length / 4 * 3 - padding);
    let offset = 0;
    for (let i = 0; i < text.length; i += 4) {
      const a = ALPHABET.indexOf(text[i]), b = ALPHABET.indexOf(text[i + 1]);
      const c = text[i + 2] === "=" ? 0 : ALPHABET.indexOf(text[i + 2]);
      const d = text[i + 3] === "=" ? 0 : ALPHABET.indexOf(text[i + 3]);
      if (i + 4 === text.length) {
        check(padding !== 2 || (b & 15) === 0, "Nonzero Base64 padding bits");
        check(padding !== 1 || (c & 3) === 0, "Nonzero Base64 padding bits");
      }
      bytes[offset++] = (a << 2) | (b >>> 4);
      if (offset < bytes.length) bytes[offset++] = (b << 4) | (c >>> 2);
      if (offset < bytes.length) bytes[offset++] = (c << 6) | d;
    }
    return bytes;
  }

  const SHA_K = Object.freeze([
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
  ]);

  function sha256(input) {
    const bytes = asBytes(input), length = bytes.length;
    check(length <= MAX_TOTAL, "SHA256 input exceeds this helper's bound");
    const padded = new Uint8Array(Math.ceil((length + 9) / 64) * 64);
    padded.set(bytes); padded[length] = 0x80;
    const bitHigh = Math.floor(length / 0x20000000), bitLow = (length * 8) >>> 0;
    for (let i = 0; i < 4; i++) {
      padded[padded.length - 8 + i] = (bitHigh >>> (24 - 8 * i)) & 255;
      padded[padded.length - 4 + i] = (bitLow >>> (24 - 8 * i)) & 255;
    }
    const h = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
               0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
    const w = new Uint32Array(64);
    const ror = (x, n) => (x >>> n) | (x << (32 - n));
    for (let offset = 0; offset < padded.length; offset += 64) {
      for (let i = 0; i < 16; i++) {
        const j = offset + i * 4;
        w[i] = (padded[j] << 24) | (padded[j + 1] << 16) | (padded[j + 2] << 8) | padded[j + 3];
      }
      for (let i = 16; i < 64; i++) {
        const s0 = ror(w[i - 15], 7) ^ ror(w[i - 15], 18) ^ (w[i - 15] >>> 3);
        const s1 = ror(w[i - 2], 17) ^ ror(w[i - 2], 19) ^ (w[i - 2] >>> 10);
        w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
      }
      let [a,b,c,d,e,f,g,q] = h;
      for (let i = 0; i < 64; i++) {
        const s1 = ror(e, 6) ^ ror(e, 11) ^ ror(e, 25);
        const ch = (e & f) ^ (~e & g);
        const t1 = (q + s1 + ch + SHA_K[i] + w[i]) >>> 0;
        const s0 = ror(a, 2) ^ ror(a, 13) ^ ror(a, 22);
        const maj = (a & b) ^ (a & c) ^ (b & c);
        const t2 = (s0 + maj) >>> 0;
        q = g; g = f; f = e; e = (d + t1) >>> 0;
        d = c; c = b; b = a; a = (t1 + t2) >>> 0;
      }
      const values = [a,b,c,d,e,f,g,q];
      for (let i = 0; i < 8; i++) h[i] = (h[i] + values[i]) >>> 0;
    }
    return h.map(value => value.toString(16).padStart(8, "0")).join("");
  }

  function parseJson(text) {
    check(typeof text === "string", "JSON input must be a string");
    let pos = 0, nodes = 0;
    const space = () => { while (pos < text.length && /[ \t\r\n]/.test(text[pos])) pos++; };
    const string = () => {
      check(text[pos++] === '"', "Expected JSON string");
      let out = "";
      while (pos < text.length) {
        const c = text[pos++];
        if (c === '"') { utf8Encode(out); return out; }
        check(c.charCodeAt(0) >= 32, "Unescaped JSON control character");
        if (c !== "\\") { out += c; continue; }
        check(pos < text.length, "Truncated JSON escape");
        const e = text[pos++];
        const escapes = {'"':'"', "\\":"\\", "/":"/", b:"\b", f:"\f", n:"\n", r:"\r", t:"\t"};
        if (Object.prototype.hasOwnProperty.call(escapes, e)) out += escapes[e];
        else {
          check(e === "u" && /^[0-9a-fA-F]{4}$/.test(text.slice(pos, pos + 4)), "Invalid JSON escape");
          out += String.fromCharCode(parseInt(text.slice(pos, pos + 4), 16)); pos += 4;
        }
      }
      fail("Unterminated JSON string");
    };
    const value = depth => {
      check(depth <= 64 && ++nodes <= 200000, "JSON structural limit exceeded");
      space();
      const c = text[pos];
      if (c === '"') return string();
      if (c === "{") {
        pos++; space(); const object = Object.create(null);
        if (text[pos] === "}") { pos++; return object; }
        while (true) {
          space(); const key = string();
          check(!Object.prototype.hasOwnProperty.call(object, key), "Duplicate JSON key");
          space(); check(text[pos++] === ":", "Expected JSON colon"); object[key] = value(depth + 1);
          space(); const end = text[pos++]; if (end === "}") return object;
          check(end === ",", "Expected JSON object separator");
        }
      }
      if (c === "[") {
        pos++; space(); const array = [];
        if (text[pos] === "]") { pos++; return array; }
        while (true) {
          array.push(value(depth + 1)); space();
          const end = text[pos++]; if (end === "]") return array;
          check(end === ",", "Expected JSON array separator");
        }
      }
      for (const [literal, result] of [["true",true],["false",false],["null",null]]) {
        if (text.slice(pos, pos + literal.length) === literal) { pos += literal.length; return result; }
      }
      const match = /^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(text.slice(pos));
      check(match, "Invalid JSON value");
      pos += match[0].length;
      const number = Number(match[0]);
      check(Number.isFinite(number), "Nonfinite JSON number");
      check(!Number.isInteger(number) || Number.isSafeInteger(number), "Unsafe JSON integer; retain original text");
      return number;
    };
    const result = value(0); space(); check(pos === text.length, "Trailing JSON data");
    return result;
  }

  function validateIdentity(report, pinsText, expectedVerifier) {
    exactKeys(report, [
      "schema","producer","verifier","pins_sha256","verifier_script_sha256",
      "original_evidence_tar_sha256","original_manifest_sha256","original_files_verified",
      "fresh_roots","owned_companions_verified","audit_row_counts","archive_integrity_verified",
      "source_and_receipt_consistency_verified","complete_transcript_verified",
      "full_action_acceptance","independent_mathematical_review","compiler_binary_rehashed_here",
      "compiler_identity","omitted_dependency_payloads_rehashed","dependency_limit","source_graph","graph_limit"
    ], "Verifier report");
    const pins = parseJson(pinsText);
    exactKeys(pins, PIN_KEYS, "Producer pins");
    check(pins.schema === "continuation-phase-artifact-verification-pins-0b33/v1", "Producer pin schema differs");
    for (const key of ["run_id","run_attempt","job_id","artifact_id","artifact_zip_bytes"])
      check(integer(pins[key]) && pins[key] > 0, "Invalid numeric producer pin");
    for (const key of ["source_commit","source_tree","workflow_sha"])
      check(typeof pins[key] === "string" && HEX40.test(pins[key]), "Invalid producer Git pin");
    for (const key of ["artifact_zip_sha256","evidence_tar_sha256"])
      check(typeof pins[key] === "string" && HEX64.test(pins[key]), "Invalid producer digest pin");
    check(pins.event === "push" || pins.event === "workflow_dispatch", "Unexpected producer event");
    check(pins.workflow_sha === pins.source_commit, "Producer workflow/source differs");
    exactKeys(expectedVerifier, ENV_KEYS, "Expected verifier identity");
    exactKeys(report.verifier, ENV_KEYS, "Reported verifier identity");
    for (const key of ENV_KEYS)
      check(typeof expectedVerifier[key] === "string" && expectedVerifier[key]
            && report.verifier[key] === expectedVerifier[key], "Verifier event identity differs: " + key);
    check(expectedVerifier.GITHUB_REPOSITORY === REPO && expectedVerifier.GITHUB_REF === VERIFIER_REF
          && HEX40.test(expectedVerifier.GITHUB_SHA) && HEX40.test(expectedVerifier.GITHUB_WORKFLOW_SHA)
          && /^[1-9][0-9]*$/.test(expectedVerifier.GITHUB_RUN_ID)
          && /^[1-9][0-9]*$/.test(expectedVerifier.GITHUB_RUN_ATTEMPT)
          && ["push","workflow_dispatch"].includes(expectedVerifier.GITHUB_EVENT_NAME),
          "Unexpected verifier event scope");
    check(String(pins.run_id) !== expectedVerifier.GITHUB_RUN_ID, "Producer and verifier run are conflated");
    const expectedProducer = {
      run_id:pins.run_id, run_attempt:pins.run_attempt, job_id:pins.job_id,
      source_commit:pins.source_commit, source_tree:pins.source_tree, workflow_sha:pins.workflow_sha,
      workflow_path:WORKFLOW, branch:PRODUCER_BRANCH, event:pins.event,
      artifact_id:pins.artifact_id,
      artifact_name:"continuation-equation-phase-integration-0b33-" + pins.run_id + "-" + pins.run_attempt,
      artifact_zip_bytes:pins.artifact_zip_bytes, artifact_digest:"sha256:" + pins.artifact_zip_sha256
    };
    exactKeys(report.producer, Object.keys(expectedProducer), "Reported producer identity");
    for (const key of Object.keys(expectedProducer))
      check(report.producer[key] === expectedProducer[key], "Original producer identity differs: " + key);
    check(report.schema === "continuation-phase-original-artifact-verification-0b33/v1"
          && report.pins_sha256 === sha256(utf8Encode(pinsText))
          && report.verifier_script_sha256 === VERIFIER_SHA256
          && report.original_evidence_tar_sha256 === pins.evidence_tar_sha256
          && HEX64.test(report.original_manifest_sha256), "Verifier report hash/schema differs");
    check(report.archive_integrity_verified === true
          && report.source_and_receipt_consistency_verified === true
          && report.complete_transcript_verified === true
          && report.fresh_roots === 35 && report.owned_companions_verified === 210
          && integer(report.original_files_verified) && report.original_files_verified > 0,
          "Verifier did not report complete original checks");
    check(report.full_action_acceptance === false && report.independent_mathematical_review === "pending"
          && report.compiler_binary_rehashed_here === false
          && report.omitted_dependency_payloads_rehashed === false
          && report.compiler_identity === "original records match preserved official compiler SHA; no compiler installed or run"
          && report.dependency_limit === "original stable-input records verified as records; absent dependency bodies not rehashed"
          && report.graph_limit === "separate source closure reconstructed from exact producer Git blobs; inherited namespace is not used as an import graph",
          "Acceptance or omitted-payload boundary differs");
    exactKeys(report.audit_row_counts, ["PUBLIC","CONTRACT","AXIOMS","ORIGIN","TOTAL"], "Audit row counts");
    check(report.audit_row_counts.PUBLIC === 265 && report.audit_row_counts.CONTRACT === 57
          && report.audit_row_counts.ORIGIN === 34 && report.audit_row_counts.TOTAL === 1
          && integer(report.audit_row_counts.AXIOMS) && report.audit_row_counts.AXIOMS >= 265,
          "Reported exhaustive transcript counts differ");
    const graph = report.source_graph;
    check(graph && graph.source_commit === pins.source_commit && graph.source_tree === pins.source_tree
          && graph.roots === 35 && integer(graph.project_modules) && graph.project_modules >= 35
          && integer(graph.source_bytes_rehashed) && graph.source_bytes_rehashed > 0
          && HEX64.test(graph.inventory_sha256) && graph.source_graph_verified === true
          && graph.compiled_here === false && graph.dependency_artifact_qualification === false,
          "Separate source graph identity or boundary differs");
    return pins;
  }

  function recover(logText, options) {
    check(typeof logText === "string" && options && typeof options.pinsText === "string",
          "Exact log text, pinsText and expected verifier identity are required");
    const logBytes = utf8Encode(logText), logSha256 = sha256(logBytes);
    if (options.expectedLogSha256 !== undefined)
      check(HEX64.test(options.expectedLogSha256) && options.expectedLogSha256 === logSha256,
            "Original verifier job log digest differs");
    let report = null, pins = null, current = null, streamIndex = 0, ended = false, total = 0;
    const documents = Object.create(null), bindings = [];
    const lines = logText.split(/\r?\n/);
    for (let lineIndex = 0; lineIndex < lines.length; lineIndex++) {
      const line = lines[lineIndex];
      if (!line.includes("PHASE_VERIFIED_") && !line.includes("PHASE_ARTIFACT_VERIFICATION")) continue;
      const match = /^(?:(?:\uFEFF)?[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]+)?Z )?(PHASE_[A-Z_]+) (.*)$/.exec(line);
      check(match, "Malformed protocol line at " + (lineIndex + 1));
      const kind = match[1], row = parseJson(match[2]);
      check(!ended, "Protocol data after final marker");
      if (kind === "PHASE_ARTIFACT_VERIFICATION_FAILED") fail("Verifier reported failure");
      if (kind === "PHASE_ARTIFACT_VERIFICATION") {
        check(report === null && streamIndex === 0 && current === null, "Duplicate or late verifier report");
        pins = validateIdentity(row, options.pinsText, options.verifier);
        report = row; continue;
      }
      check(report !== null, "Protocol stream precedes verifier report");
      if (kind === "PHASE_VERIFIED_STREAM") {
        exactKeys(row, ["name","bytes","sha256","chunks","encoding"], "Stream header");
        check(current === null && streamIndex < STREAMS.length && row.name === STREAMS[streamIndex],
              "Unexpected, duplicate or reordered stream");
        check(integer(row.bytes) && row.bytes <= MAX_STREAM && HEX64.test(row.sha256)
              && row.chunks === Math.max(1, Math.ceil(row.bytes / 3072))
              && row.encoding === "base64-of-original-bytes", "Invalid stream header");
        total += row.bytes; check(total <= MAX_TOTAL, "Total recovered data exceeds the bound");
        current = {header:row, next:0, offset:0, data:new Uint8Array(row.bytes)};
      } else if (kind === "PHASE_VERIFIED_CHUNK") {
        exactKeys(row, ["name","index","bytes","sha256","data"], "Chunk");
        check(current !== null && row.name === current.header.name && row.index === current.next
              && current.next < current.header.chunks, "Missing, duplicate or reordered chunk");
        const bytes = base64Decode(row.data);
        const expectedBytes = Math.min(3072, current.header.bytes - current.offset);
        check(integer(row.bytes) && row.bytes === expectedBytes && bytes.length === expectedBytes
              && HEX64.test(row.sha256) && sha256(bytes) === row.sha256, "Chunk length or digest differs");
        current.data.set(bytes, current.offset); current.offset += bytes.length; current.next++;
      } else if (kind === "PHASE_VERIFIED_STREAM_END") {
        exactKeys(row, ["name","sha256","chunks"], "Stream end");
        check(current !== null && row.name === current.header.name
              && row.sha256 === current.header.sha256 && row.chunks === current.header.chunks
              && current.next === current.header.chunks && current.offset === current.header.bytes,
              "Incomplete or mismatched stream end");
        check(sha256(current.data) === row.sha256, "Whole stream digest differs");
        const text = utf8Decode(current.data);
        check(sha256(utf8Encode(text)) === row.sha256, "UTF-8 recovery is not lossless");
        documents[row.name] = text;
        bindings.push({name:row.name, bytes:current.offset, sha256:row.sha256, chunks:row.chunks});
        current = null; streamIndex++;
      } else if (kind === "PHASE_ARTIFACT_VERIFICATION_END") {
        exactKeys(row, ["streams","producer_run_id","independent_mathematical_review","full_action_acceptance"],
                  "Verification end");
        check(current === null && streamIndex === STREAMS.length && row.streams === STREAMS.length
              && row.producer_run_id === pins.run_id && row.independent_mathematical_review === "pending"
              && row.full_action_acceptance === false, "Incomplete final marker or changed acceptance boundary");
        ended = true;
      } else fail("Unknown protocol marker");
    }
    check(report !== null && ended && current === null && streamIndex === STREAMS.length,
          "Missing final marker or incomplete exact ten-stream inventory");
    check(bindings[0].sha256 === report.original_manifest_sha256
          && bindings[9].sha256 === report.source_graph.inventory_sha256,
          "Report and recovered manifest/source graph hashes disagree");
    return {
      schema:VERSION, logSha256, report, producer:pins, verifier:options.verifier,
      bindings, documents, recoveredStreams:STREAMS.length,
      transportIntegrityVerified:true, originalArtifactReverifiedHere:false,
      mathematicalReview:"pending", fullActionAcceptance:false,
      limitation:"Exact log transport and report bindings only; no archive, compiler or omitted dependency verification"
    };
  }

  function selfTest(reviewedVerifierSource) {
    const passed = [];
    const test = (name, operation) => { operation(); passed.push(name); };
    const reject = (name, operation) => test(name, () => {
      let rejected = false; try { operation(); } catch (_) { rejected = true; }
      check(rejected, "Negative test accepted: " + name);
    });
    const vectors = [
      ["empty", "", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"],
      ["abc", "abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"],
      ["NIST-56", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
       "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"]
    ];
    for (const [name,text,digest] of vectors)
      test("SHA256 " + name, () => check(sha256(utf8Encode(text)) === digest, "Known SHA256 vector differs"));
    test("reviewed verifier source SHA256", () =>
      check(typeof reviewedVerifierSource === "string" && sha256(utf8Encode(reviewedVerifierSource)) === VERIFIER_SHA256,
            "Reviewed verifier source bytes differ"));
    test("RFC4648 Base64", () => {
      for (const [plain,encoded] of [["",""],["f","Zg=="],["fo","Zm8="],["foo","Zm9v"],["foob","Zm9vYg=="],
                                      ["fooba","Zm9vYmE="],["foobar","Zm9vYmFy"]])
        check(base64Encode(utf8Encode(plain)) === encoded && utf8Decode(base64Decode(encoded)) === plain,
              "Known Base64 vector differs");
    });
    const unicode = "A".repeat(3071) + "😀" + "\u0000ASCII π ∞ → ℝ 😀 𝄞 e\u0301 \ufeff\n".repeat(200);
    test("strict Unicode codec roundtrip", () => {
      const bytes = utf8Encode(unicode);
      check(utf8Decode(bytes) === unicode && utf8Decode(base64Decode(base64Encode(bytes))) === unicode,
            "Unicode codec roundtrip differs");
    });
    reject("UTF8 unpaired high surrogate", () => utf8Encode("\ud800"));
    reject("UTF8 unpaired low surrogate", () => utf8Encode("\udc00"));
    for (const [name,bytes] of [
      ["overlong",[0xc0,0x80]], ["surrogate",[0xed,0xa0,0x80]],
      ["out of range",[0xf4,0x90,0x80,0x80]], ["truncated",[0xe2,0x82]], ["continuation",[0x80]]
    ]) reject("UTF8 rejects " + name, () => utf8Decode(new Uint8Array(bytes)));
    for (const encoded of ["Zg=", "Zh==", "Zm9=", " Zg==", "Zg==\n", "Zg==AAAA"])
      reject("Base64 rejects " + JSON.stringify(encoded), () => base64Decode(encoded));
    reject("JSON duplicate keys", () => parseJson('{"x":1,"x":2}'));
    reject("JSON unsafe integer", () => parseJson('{"x":9007199254740993}'));

    // Synthetic protocol only: these values are not producer/verifier evidence
    // and must never be copied into a real pins.json.
    const pins = {
      schema:"continuation-phase-artifact-verification-pins-0b33/v1",
      run_id:1, run_attempt:1, job_id:2, source_commit:"a".repeat(40), source_tree:"b".repeat(40),
      workflow_sha:"a".repeat(40), event:"push", artifact_id:3, artifact_zip_bytes:4,
      artifact_zip_sha256:"c".repeat(64), evidence_tar_sha256:"d".repeat(64)
    };
    const pinsText = JSON.stringify(pins) + "\n";
    const verifier = {
      GITHUB_REPOSITORY:REPO, GITHUB_REF:VERIFIER_REF, GITHUB_SHA:"e".repeat(40),
      GITHUB_WORKFLOW_SHA:"e".repeat(40), GITHUB_RUN_ID:"5", GITHUB_RUN_ATTEMPT:"1", GITHUB_EVENT_NAME:"push"
    };
    const documents = STREAMS.map((name,index) => JSON.stringify({synthetic_fixture_only:true,name,index}) + "\n");
    documents[8] = unicode;
    const report = {
      schema:"continuation-phase-original-artifact-verification-0b33/v1",
      producer:{
        run_id:1,run_attempt:1,job_id:2,source_commit:pins.source_commit,source_tree:pins.source_tree,
        workflow_sha:pins.workflow_sha,workflow_path:WORKFLOW,branch:PRODUCER_BRANCH,event:"push",
        artifact_id:3,artifact_name:"continuation-equation-phase-integration-0b33-1-1",
        artifact_zip_bytes:4,artifact_digest:"sha256:" + pins.artifact_zip_sha256
      }, verifier, pins_sha256:sha256(utf8Encode(pinsText)),verifier_script_sha256:VERIFIER_SHA256,
      original_evidence_tar_sha256:pins.evidence_tar_sha256,original_manifest_sha256:sha256(utf8Encode(documents[0])),
      original_files_verified:1,fresh_roots:35,owned_companions_verified:210,
      audit_row_counts:{PUBLIC:265,CONTRACT:57,AXIOMS:265,ORIGIN:34,TOTAL:1},
      archive_integrity_verified:true,source_and_receipt_consistency_verified:true,complete_transcript_verified:true,
      full_action_acceptance:false,independent_mathematical_review:"pending",compiler_binary_rehashed_here:false,
      compiler_identity:"original records match preserved official compiler SHA; no compiler installed or run",
      omitted_dependency_payloads_rehashed:false,
      dependency_limit:"original stable-input records verified as records; absent dependency bodies not rehashed",
      graph_limit:"separate source closure reconstructed from exact producer Git blobs; inherited namespace is not used as an import graph",
      source_graph:{
        source_commit:pins.source_commit,source_tree:pins.source_tree,roots:35,project_modules:35,
        source_bytes_rehashed:1,inventory_sha256:sha256(utf8Encode(documents[9])),
        source_graph_verified:true,compiled_here:false,dependency_artifact_qualification:false
      }
    };
    const lines = ["PHASE_ARTIFACT_VERIFICATION " + JSON.stringify(report)];
    for (let index = 0; index < STREAMS.length; index++) {
      const bytes = utf8Encode(documents[index]), name = STREAMS[index], digest = sha256(bytes);
      const count = Math.max(1, Math.ceil(bytes.length / 3072));
      lines.push("PHASE_VERIFIED_STREAM " + JSON.stringify({
        name,bytes:bytes.length,sha256:digest,chunks:count,encoding:"base64-of-original-bytes"
      }));
      for (let chunk = 0; chunk < count; chunk++) {
        const body = bytes.slice(chunk * 3072, (chunk + 1) * 3072);
        lines.push("PHASE_VERIFIED_CHUNK " + JSON.stringify({
          name,index:chunk,bytes:body.length,sha256:sha256(body),data:base64Encode(body)
        }));
      }
      lines.push("PHASE_VERIFIED_STREAM_END " + JSON.stringify({name,sha256:digest,chunks:count}));
    }
    lines.push("PHASE_ARTIFACT_VERIFICATION_END " + JSON.stringify({
      streams:10,producer_run_id:1,independent_mathematical_review:"pending",full_action_acceptance:false
    }));
    const log = lines.join("\n") + "\n", options = {pinsText,verifier};
    test("Unicode ten-stream multi-chunk recovery", () => {
      const result = recover(log, options);
      check(result.documents[STREAMS[8]] === unicode && result.bindings[8].chunks > 1
            && result.recoveredStreams === 10 && result.fullActionAcceptance === false, "Recovery fixture differs");
    });
    test("timestamped GitHub log recovery", () => {
      const stamped = lines.map(line => "2026-12-09T00:00:00.0000000Z " + line).join("\r\n") + "\r\n";
      check(recover(stamped, options).documents[STREAMS[8]] === unicode, "Timestamped recovery differs");
    });
    test("single BOM before timestamp preserves original bytes and streams", () => {
      const stamped = lines.map((line, i) => (i % 2 === 0 ? "\ufeff" : "")
        + "2026-12-09T00:00:00.0000000Z " + line).join("\n") + "\n";
      const expectedLogSha256 = sha256(utf8Encode(stamped));
      const result = recover(stamped, {...options, expectedLogSha256});
      check(result.documents[STREAMS[8]] === unicode && result.logSha256 === expectedLogSha256
            && result.recoveredStreams === 10 && result.fullActionAcceptance === false,
            "Timestamp BOM handling changed original bytes, stream content or acceptance");
    });
    reject("double BOM before timestamp", () =>
      recover("\ufeff\ufeff2026-12-09T00:00:00.0000000Z " + log, options));
    reject("BOM before untimestamped protocol", () => recover("\ufeff" + log, options));
    reject("BOM after timestamp before protocol", () =>
      recover("2026-12-09T00:00:00.0000000Z \ufeff" + log, options));
    reject("BOM between protocol marker and JSON", () =>
      recover(log.replace("PHASE_ARTIFACT_VERIFICATION ", "PHASE_ARTIFACT_VERIFICATION \ufeff"), options));
    reject("BOM before malformed timestamp", () =>
      recover("\ufeffnot-a-timestamp " + log, options));
    reject("missing final marker", () => recover(lines.slice(0, -1).join("\n"), options));
    const chunkAt = lines.findIndex(line => line.startsWith("PHASE_VERIFIED_CHUNK "));
    reject("missing chunk", () => recover(lines.filter((_,i) => i !== chunkAt).join("\n"), options));
    reject("duplicate chunk", () => {
      const changed = lines.slice(); changed.splice(chunkAt, 0, lines[chunkAt]);
      recover(changed.join("\n"), options);
    });
    const alterFrame = (index, update) => {
      const changed = lines.slice(), split = changed[index].indexOf(" ");
      const row = JSON.parse(changed[index].slice(split + 1));
      update(row); changed[index] = changed[index].slice(0, split + 1) + JSON.stringify(row);
      return changed.join("\n");
    };
    reject("wrong chunk digest", () => recover(alterFrame(chunkAt, row => { row.sha256 = "0".repeat(64); }), options));
    reject("wrong chunk length", () => recover(alterFrame(chunkAt, row => { row.bytes++; }), options));
    reject("reordered chunk index", () => recover(alterFrame(chunkAt, row => { row.index++; }), options));
    reject("wrong whole-stream digest", () => {
      const changed = lines.slice();
      for (const index of [1,3]) {
        const split = changed[index].indexOf(" "), row = JSON.parse(changed[index].slice(split + 1));
        row.sha256 = "0".repeat(64);
        changed[index] = changed[index].slice(0, split + 1) + JSON.stringify(row);
      }
      recover(changed.join("\n"), options);
    });
    reject("wrong stream byte count", () => recover(alterFrame(1, row => { row.bytes++; }), options));
    reject("wrong stream order", () => recover(alterFrame(1, row => { row.name = STREAMS[1]; }), options));
    reject("wrong final stream count", () =>
      recover(alterFrame(lines.length - 1, row => { row.streams = 9; }), options));
    reject("duplicate stream", () => {
      const changed = lines.slice(); changed.splice(4, 0, ...lines.slice(1,4));
      recover(changed.join("\n"), options);
    });
    reject("data after final marker", () => recover(log + lines[chunkAt] + "\n", options));
    reject("changed acceptance", () => recover(log.replace('"full_action_acceptance":false','"full_action_acceptance":true'), options));
    reject("wrong verifier identity", () => recover(log, {pinsText,verifier:{...verifier,GITHUB_RUN_ID:"6"}}));
    reject("wrong log digest", () => recover(log, {...options,expectedLogSha256:"0".repeat(64)}));
    return {
      schema:"phase-artifact-log-recovery-self-test-0b33/v1",
      tests:passed.length,passed,reviewedVerifierSha256:VERIFIER_SHA256,
      syntheticFixtureOnly:true,actualProducerTranscriptRecovered:false,
      mathematicalReview:"pending",fullActionAcceptance:false
    };
  }

  return Object.freeze({
    version:VERSION, verifierSha256:VERIFIER_SHA256, streamNames:STREAMS,
    utf8Encode,utf8Decode,base64Encode,base64Decode,sha256,parseJson,recover,selfTest
  });
})();
