// Reconstruct only the audited rendered page from immutable, already accepted inputs.
// This does not run Lean, the publisher, or the complete blueprint builder.
// The encoding below matches blueprint/build.py write_page; it first verifies
// that the entire baseline payload roundtrips byte-for-byte under that encoding.
function pythonJson(value) {
  if (value === null || typeof value !== "object") return JSON.stringify(value);
  if (Array.isArray(value)) return "[" + value.map(pythonJson).join(", ") + "]";
  return "{" + Object.entries(value).map(([k,v]) => JSON.stringify(k) + ": " + pythonJson(v)).join(", ") + "}";
}
function requireValue(ok, message) { if (!ok) throw new Error(message); }
function replaceExactlyOnce(text, from, to) {
  requireValue(from.length > 0 && text.split(from).length === 2, "Replacement must occur exactly once");
  return text.replace(from, () => to);
}
function reconstructRenderedPage(input) {
  const {baselineHtml, baselineSvg, target, sourceHashes, newSvg, milestoneSha256, generated} = input;
  const action = "face-pregluing--disc-coherent-physical-equation";
  const matches = [...baselineHtml.matchAll(/const data = (.*);\n/g)];
  requireValue(matches.length === 1, "Exactly one baseline payload required");
  const raw = matches[0][1], data = JSON.parse(raw);
  const encode = value => pythonJson(value).replaceAll("<", "\\u003c");
  requireValue(encode(data) === raw, "Baseline Python JSON encoding must roundtrip exactly");
  const index = data.nodes.findIndex(n => n.id === action);
  requireValue(index >= 0 && data.nodes.filter(n => n.id === action).length === 1, "Exact target required");
  const old = data.nodes[index];
  requireValue(old.status === "open" && target.status === "conditional" && target.id === action, "Original status transition required");
  const generatedFields = ["sources", "mathReferences", "mathContext", "mathReferenceNote"];
  const allowedFields = ["status", "conditionalOn", "files", "evidence", ...generatedFields];
  const immutable = node => Object.fromEntries(Object.entries(node).filter(([k]) => !allowedFields.includes(k)));
  requireValue(pythonJson(immutable(old)) === pythonJson(immutable(target)), "Original mathematical contract must be identical");
  requireValue(new Set(target.files).size === target.files.length, "Duplicate target sources");
  const hashes = {...Object.fromEntries(old.sources.map(s => [s.path, s.sha256])), ...sourceHashes};
  const next = JSON.parse(JSON.stringify(target));
  next.sources = target.files.map(path => {
    requireValue(/^[0-9a-f]{64}$/.test(hashes[path]), "Missing accepted source hash: " + path);
    return {path, sha256: hashes[path]};
  });
  for (const key of generatedFields.slice(1)) next[key] = old[key];
  requireValue(/^[0-9a-f]{64}$/.test(milestoneSha256), "Milestone digest required");
  requireValue(/^2026-12-09T\d{2}:\d{2}:\d{2}(\.\d+)?\+00:00$/.test(generated), "Explicit UTC recovery timestamp required");
  data.nodes[index] = next;
  data.meta.generated = generated;
  data.meta.source_digest = milestoneSha256;
  let page = replaceExactlyOnce(baselineHtml, "const data = " + raw + ";\n", "const data = " + encode(data) + ";\n");
  page = replaceExactlyOnce(page, baselineSvg, newSvg);
  page = replaceExactlyOnce(page, '<span><i class="key open"></i>Open (178)</span>', '<span><i class="key open"></i>Open (177)</span>');
  page = replaceExactlyOnce(page, '<span><i class="key conditional"></i>Conditional (7)</span>', '<span><i class="key conditional"></i>Conditional (8)</span>');
  return page;
}
