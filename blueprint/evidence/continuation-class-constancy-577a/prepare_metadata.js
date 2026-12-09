/*
 * Continuation class constancy: bounded POST-ACCEPTANCE blueprint preparation.
 *
 * Pure JavaScript; no filesystem, network, Git, clock, or branch operations.
 * Calling this function returns proposed file bytes. It never publishes them.
 * It is an application aid, not the independent compiler/evidence reviewer.
 *
 * The caller must authenticate acceptanceText and manifestText through the
 * reviewed receiver, then supply their independently known SHA-256 values in
 * authority. All blueprint/source texts must be fetched at integrationCommit.
 * Pending/failed runs are rejected. Do not invent an acceptance report.
 *
 * Input:
 * {
 *   integrationCommit: 40-hex current integration commit,
 *   date: "YYYY-MM-DD",                        // user-facing date, supplied
 *   blueprintTexts: {                        // exact current UTF-8 bytes
 *     "blueprint/milestones.json": ...,
 *     "blueprint/frozen.json": ...,
 *     "blueprint/frozen_layout.json": ...,
 *     "blueprint/frozen.lock.json": ...,
 *     "blueprint/layout_areas.json": ...,
 *     "blueprint/evidence/complete-source-audit.json": ...,
 *     "blueprint/build.py": ...
 *   },
 *   layoutChangesText: tracked layout/exact-changes.json bytes,
 *   originalActionText: tracked original-action.json bytes,
 *   acceptanceText, manifestText, mathematicalReviewText,
 *   ownedSources: {repositoryLeanPath: currentExactSource}, // exactly ten
 *   acceptancePath: "blueprint/evidence/.../acceptance.json",
 *   manifestPath: "blueprint/evidence/.../manifest.json",
 *   reviewPath: "blueprint/evidence/.../mathematical-review.md",
 *   authority: {
 *     sourceCommit, runId, attempt, artifactId,
 *     acceptanceSha256, manifestSha256, reviewSha256
 *   }
 * }
 *
 * Return { files, evidenceFiles, diagnostics }.
 * files has exactly five proposed blueprint files. evidenceFiles carries the
 * three exact authenticated texts which must accompany those metadata links.
 * Review and publish in one concrete integration after rechecking latest main.
 * The unchanged normal blueprint/build.py must still run on the final tree.
 */


function utf8Bytes(s) {
  const out = [];
  for (const ch of s) {
    let c = ch.codePointAt(0);
    if (c >= 0xD800 && c <= 0xDFFF) c = 0xFFFD;
    if (c < 128) out.push(c);
    else if (c < 2048) out.push(192 | (c >>> 6), 128 | (c & 63));
    else if (c < 65536) out.push(224 | (c >>> 12), 128 | ((c >>> 6) & 63), 128 | (c & 63));
    else out.push(240 | (c >>> 18), 128 | ((c >>> 12) & 63), 128 | ((c >>> 6) & 63), 128 | (c & 63));
  }
  return out;
}
function shaPadding(bytes) {
  const padded = new Uint8Array(Math.ceil((bytes.length + 9) / 64) * 64);
  padded.set(bytes); padded[bytes.length] = 128;
  const bits = BigInt(bytes.length) * 8n;
  for (let i = 0; i < 8; i++) padded[padded.length - 1 - i] = Number((bits >> BigInt(8*i)) & 255n);
  return padded;
}
function sha256Bytes(bytes) {
  const K = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const p = shaPadding(bytes), view = new DataView(p.buffer), w = new Uint32Array(64);
  const r = (x,n) => (x >>> n) | (x << (32-n));
  for (let offset=0; offset<p.length; offset+=64) {
    for(let i=0;i<16;i++) w[i]=view.getUint32(offset+i*4,false);
    for(let i=16;i<64;i++) {
      const x=w[i-15], y=w[i-2];
      w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;
    }
    let [a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++) {
      const t1=(h+(r(e,6)^r(e,11)^r(e,25))+((e&f)^((~e)&g))+K[i]+w[i])>>>0;
      const t2=((r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    const V=[a,b,c,d,e,f,g,h];
    for(let i=0;i<8;i++) H[i]=(H[i]+V[i])>>>0;
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function sha256Utf8(s) { return sha256Bytes(utf8Bytes(s)); }

function pyCanonical577a(v) {
  if (v === null || typeof v === "string" || typeof v === "boolean")
    return JSON.stringify(v);
  if (typeof v === "number") {
    if (!Number.isSafeInteger(v)) throw Error("Non-integral action field");
    return JSON.stringify(v);
  }
  if (Array.isArray(v)) return "[" + v.map(pyCanonical577a).join(", ") + "]";
  if (typeof v === "object")
    return "{" + Object.keys(v).sort().map(k =>
      JSON.stringify(k) + ": " + pyCanonical577a(v[k])).join(", ") + "}";
  throw Error("Unsupported action field");
}

function prepareContinuationClassConstancy577a(input) {
  const ACTION = "transverse-test-image--continuation-class-local-constancy";
  const OLD = "JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.";
  const NEW = "JainFirst.Unconditional.ContinuationClassLocalConstancy.";
  const ORIGINS = ["Radial", "Class", "RegularWitnessRegion", "RegularWitnessClass",
    "RegularWitnessReadback", "RegularWitnessMoving"].map(x => OLD + x)
    .concat(["Topology", "Main", "Consumer"].map(x => NEW + x));
  const AUDIT = NEW + "Audit", ROOTS = [...ORIGINS, AUDIT].sort();
  const sourcePath = m => m.replaceAll(".", "/") + ".lean";
  const SOURCES = ROOTS.map(sourcePath), ORIGIN_SOURCES = ORIGINS.map(sourcePath);
  const SCOPE = "continuationClassLocalConstancy577a";
  const CHECKER_SHA = "949f549d99c05cecabbcf91a498c878f396328cd84b68172c2f8565f1a925495";
  const PATCH_SHA = "29513470a60e24dfe62a3727da152b7e9003e68ac260534c4a345805b6663eff";
  const BUILD_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3";
  const ORIGINAL_DIGEST = "334fdc414c0370746520a93cd6bbc3ae08e5dc2302f4b844bc6e656f53e6881f";
  const GENERATED = new Set(["sources", "mathReferences", "mathContext", "mathReferenceNote"]);
  const originalNeeds = ["continuation-analysis--native-local-zeros", "signed-classes",
    "native-labelled-square", "capped-weights--continuation-moving-track-labels"];
  const correctedNeeds = [...originalNeeds.slice(0, 3), "continuation-regularity"];
  const bp = "blueprint/", auditPath = bp + "evidence/complete-source-audit.json";
  const require = (p, message) => { if (!p) throw Error(message); };
  const clone = v => JSON.parse(JSON.stringify(v));
  const sortedValue = v => Array.isArray(v) ? v.map(sortedValue) :
    v !== null && typeof v === "object" ? Object.fromEntries(
      Object.keys(v).sort().map(k => [k, sortedValue(v[k])])) : v;
  const same = (a, b) => JSON.stringify(sortedValue(a)) === JSON.stringify(sortedValue(b));
  const json = v => JSON.stringify(v, null, 2) + "\n";
  const hash = s => { require(typeof s === "string", "Missing exact UTF-8 text"); return sha256Utf8(s); };
  const isHash = x => typeof x === "string" && /^[a-f0-9]{64}$/.test(x);
  const isCommit = x => typeof x === "string" && /^[a-f0-9]{40}$/.test(x);
  const isPositive = x => Number.isSafeInteger(x) && x > 0;
  const keySet = (x, keys) => same(Object.keys(x).sort(), [...keys].sort());
  const digest = n => hash(pyCanonical577a(Object.fromEntries(
    Object.entries(n).filter(([k]) => !GENERATED.has(k)))));
  const counts = nodes => nodes.reduce((a, n) => {
    require(["proved", "open", "conditional", "partial"].includes(n.status), "Unknown node status");
    a[n.status] = (a[n.status] || 0) + 1; return a;
  }, {});
  const safeEvidencePath = p => typeof p === "string" &&
    /^blueprint\/evidence\/[A-Za-z0-9_./-]+$/.test(p) &&
    !p.split("/").some(x => !x || x === "." || x === "..");

  require(isCommit(input.integrationCommit), "Missing exact integration commit");
  require(typeof input.date === "string" && /^\d{4}-\d\d-\d\d$/.test(input.date),
    "Supply the user-facing date");
  const authority = input.authority;
  require(authority && isCommit(authority.sourceCommit) &&
    isPositive(authority.runId) && isPositive(authority.attempt) &&
    isPositive(authority.artifactId), "Missing independently authenticated source/run/artifact");
  for (const [textKey, hashKey] of [["acceptanceText", "acceptanceSha256"],
    ["manifestText", "manifestSha256"], ["mathematicalReviewText", "reviewSha256"]]) {
    require(isHash(authority[hashKey]) && hash(input[textKey]) === authority[hashKey],
      "Authenticated text/hash mismatch: " + textKey);
  }
  const evidencePaths = [input.acceptancePath, input.manifestPath, input.reviewPath];
  require(evidencePaths.every(safeEvidencePath) && new Set(evidencePaths).size === 3,
    "Supply three distinct safe repository evidence paths");
  require(hash(input.layoutChangesText) === PATCH_SHA, "Unreviewed layout patch");
  const acceptance = JSON.parse(input.acceptanceText), manifest = JSON.parse(input.manifestText);
  require(acceptance.schema === "continuation-class-constancy-independent-acceptance-577a/v1" &&
    acceptance.status === "accepted" && acceptance.action === ACTION &&
    acceptance.source_commit === authority.sourceCommit && isCommit(acceptance.integration_base),
    "No accepted report for this exact action/source");
  require(acceptance.independent_checker_sha256 === CHECKER_SHA, "Unreviewed independent checker");
  require(acceptance.official_run.id === authority.runId &&
    acceptance.official_run.attempt === authority.attempt &&
    acceptance.artifact.id === authority.artifactId, "Acceptance/run/artifact identity mismatch");
  require(acceptance.official_run.url === "https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/" +
    authority.runId, "Unexpected official run URL");
  for (const d of [acceptance.official_run.metadata_sha256, acceptance.artifact.metadata_sha256,
    acceptance.artifact.zip_sha256, acceptance.artifact.archive_sha256])
    require(isHash(d), "Missing authenticated artifact/metadata digest");
  require(manifest.schema === "continuation-class-constancy-scoped-evidence-577a/v1" &&
    manifest.action === ACTION && manifest.source_commit === authority.sourceCommit &&
    manifest.build_status === "strict-roots-passed-review-required" &&
    manifest.strict_results_present === true && manifest.borrowed_inventory_present === true &&
    manifest.borrowed_dependency_files_included === false &&
    same(manifest.owned_roots, ROOTS) && same(manifest.audit_roots, [AUDIT]),
    "Producer manifest is not the accepted ten-root scope");
  require(manifest.producer.GITHUB_REPOSITORY === "gexahedron/unit-vector-flows-lean" &&
    manifest.producer.GITHUB_RUN_ID === String(authority.runId) &&
    manifest.producer.GITHUB_RUN_ATTEMPT === String(authority.attempt),
    "Producer run metadata differs from independent acceptance");
  require(acceptance.artifact.complete_inventory_files === Object.keys(manifest.files).length &&
    acceptance.artifact.uncompressed_bytes === manifest.uncompressed_bytes,
    "Accepted packet inventory does not match the authenticated manifest");
  const ce = acceptance.compiler_evidence, ea = acceptance.exhaustive_audit;
  require(ce.fresh_roots === 10 && ce.fresh_output_companions === 60 &&
    isHash(ce.compiler_sha256) && ce.compiler_sha256 === manifest.identity.compiler_sha256 &&
    ce.compiler_version === manifest.identity.compiler_version &&
    ce.compiler_version.includes("version 4.36.0"), "Wrong fresh compiler scope");
  require(keySet(ea.origins, ORIGINS) && Object.keys(ea.public_types).length === 23 &&
    ea.totals.required_public === 23 && ea.totals.required_theorems === 19 &&
    ea.totals.required_definitions === 4 && ea.totals.required_inductives === 0 &&
    same([...ea.totals.distinct_axioms].sort(), ["Classical.choice", "Quot.sound", "propext"]),
    "Wrong exhaustive nine-origin/public/Std3 audit");
  require(acceptance.mathematical_review.review_sha256 === authority.reviewSha256 &&
    acceptance.mathematical_review.original_action_sha256 === hash(input.originalActionText) &&
    keySet(acceptance.mathematical_review.source_sha256, ORIGIN_SOURCES),
    "Mathematical review does not bind the original contract and nine origins");

  require(keySet(input.ownedSources, SOURCES), "Supply exactly the ten current owned Lean sources");
  const sourceHashes = {};
  for (const path of SOURCES) {
    const text = input.ownedSources[path], h = hash(text), item = manifest.files["source/" + path];
    require(item && item.sha256 === h && item.bytes === utf8Bytes(text).length,
      "Current integration source differs from accepted packet: " + path);
    if (ORIGIN_SOURCES.includes(path))
      require(acceptance.mathematical_review.source_sha256[path] === h,
        "Mathematical review/source mismatch: " + path);
    sourceHashes[path] = h;
  }
  const reviewedRows = Object.fromEntries([...input.mathematicalReviewText.matchAll(
    /\| \x60([^\x60]+\.lean)\x60 \| \x60([0-9a-f]{64})\x60 \|/g)].map(m => [m[1], m[2]]));
  require(same(reviewedRows, acceptance.mathematical_review.source_sha256) &&
    input.mathematicalReviewText.includes("PASS for the original mathematical contract") &&
    input.mathematicalReviewText.includes(sourceHashes[sourcePath(AUDIT)]),
    "Original-contract review text is not the accepted exact source review");

  const names = ["milestones.json", "frozen.json", "frozen_layout.json", "frozen.lock.json",
    "layout_areas.json", "evidence/complete-source-audit.json"];
  const data = {};
  for (const name of names) {
    const raw = input.blueprintTexts[bp + name];
    require(typeof raw === "string", "Missing current blueprint: " + name);
    data[name] = JSON.parse(raw);
    require(json(data[name]) === raw, "Noncanonical current formatting; refuse unrelated churn: " + name);
  }
  require(hash(input.blueprintTexts[bp + "build.py"]) === BUILD_SHA, "Renderer/guards changed; rereview required");
  const milestones = data["milestones.json"], frozen = data["frozen.json"],
    layout = data["frozen_layout.json"], lock = data["frozen.lock.json"],
    areas = data["layout_areas.json"], audit = data["evidence/complete-source-audit.json"];
  const original = JSON.parse(input.originalActionText);
  const byId = new Map(milestones.nodes.map(n => [n.id, n]));
  require(byId.size === milestones.nodes.length, "Duplicate action ID");
  const target = byId.get(ACTION), frozenTarget = frozen.nodes.filter(n => n.id === ACTION);
  require(target && frozenTarget.length === 1 && target.status === "open" &&
    same(target, original) && digest(target) === ORIGINAL_DIGEST &&
    same(target.needs, originalNeeds), "Original Open action has drifted; rereview required");
  require(input.mathematicalReviewText.includes(target.statement) &&
    input.mathematicalReviewText.includes(target.assumptions), "Review omits the original exact contract");
  require(milestones.meta.sourceAudit === "evidence/complete-source-audit.json" &&
    audit.schema === "jain-first.complete-blueprint-source-audit.v1" &&
    keySet(audit.activeContracts, byId.keys()), "Unexpected active source-audit schema");
  for (const n of milestones.nodes)
    require(audit.activeContracts[n.id].nodeSha256 === digest(n),
      "Pre-existing source-review drift: " + n.id);
  require(audit[SCOPE] === undefined, "Scope already recorded; refuse duplicate promotion");
  const oldReview = clone(audit.activeContracts[ACTION]);
  require(oldReview.sourceChecks.length === 2 &&
    oldReview.sourceChecks[0].path === "JainFirst/Pairwise/ContinuationNativeLabelledClass.lean" &&
    oldReview.sourceChecks[1].path === "JainFirst/Pairwise/NativeSelectedContinuationZeroChartsSelectedHomeomorph.lean",
    "Original statement checks changed; rereview required");
  const beforeCounts = counts(milestones.nodes);
  require(same(audit.statusCounts, beforeCounts) && audit.activeNodeCount === milestones.nodes.length &&
    audit.activeEdgeCount === milestones.nodes.reduce((n, x) => n + x.needs.length, 0),
    "Current audit inventory/counts drifted");
  for (const name of ["frozen.json", "frozen_layout.json", "layout_areas.json"])
    require(lock.files[name] === hash(input.blueprintTexts[bp + name]), "Current frozen lock mismatch: " + name);
  const structure = () => ({groups: milestones.meta.groups, nodes: milestones.nodes.map(n =>
    Object.fromEntries(["id", "title", "group", "needs"].map(k => [k, n[k]])))});
  require(same(structure(), frozen) && lock.nodes === milestones.nodes.length &&
    lock.edges === audit.activeEdgeCount, "Current frozen graph inventory mismatch");
  for (const id of correctedNeeds)
    require(byId.get(id)?.status === "proved", "Corrected prerequisite is not Formalized: " + id);

  // Rebase the reviewed edits by stable SVG group IDs. Old numeric indices are
  // used only to identify the saved groups, never to address the current tree.
  const indexToID = {127:"edge1199",652:"edge1200",1240:"edge1201",1788:"edge1198",
    1928:"edge1203",3002:"node-" + ACTION};
  const edits = JSON.parse(input.layoutChangesText)["frozen_layout.json"];
  require(edits.length === 25, "Expected exactly 25 reviewed layout edits");
  const allGroups = [], visit = n => {
    if (n.attributes?.class === "node" || n.attributes?.class === "edge") allGroups.push(n);
    for (const c of n.children || []) visit(c);
  };
  visit(layout);
  const groupMap = new Map(allGroups.map(g => [g.attributes.id, g]));
  require(groupMap.size === allGroups.length, "Duplicate SVG node/edge group ID");
  const changedIDs = new Set(Object.values(indexToID));
  const unchangedGroups = new Map(allGroups.filter(g => !changedIDs.has(g.attributes.id))
    .map(g => [g.attributes.id, JSON.stringify(g)]));
  const readAt = (x, path) => path.reduce((a, k) => a[k], x);
  for (const e of edits) {
    require(e.path[0] === "children" && e.path[1] === 0 && e.path[2] === "children",
      "Unexpected saved layout addressing");
    const id = indexToID[e.path[3]], g = groupMap.get(id), path = e.path.slice(4);
    require(g && path.length && same(readAt(g, path), e.before),
      "Current layout edit precondition differs: " + id + "/" + path.join("/"));
    const parent = readAt(g, path.slice(0, -1));
    parent[path[path.length - 1]] = clone(e.after);
  }
  const tag = (n, t) => n.tag === "{http://www.w3.org/2000/svg}" + t;
  const findTag = (n, t) => {
    if (tag(n, t)) return n;
    for (const c of n.children || []) { const r = findTag(c, t); if (r) return r; }
  };
  const title = g => findTag(g, "title").text;
  const nodeGroups = allGroups.filter(g => g.attributes.class === "node");
  const edgeGroups = allGroups.filter(g => g.attributes.class === "edge");
  require(nodeGroups.length === lock.nodes && edgeGroups.length === lock.edges &&
    keySet(Object.fromEntries(nodeGroups.map(g => [g.attributes.id.slice(5), true])), byId.keys()),
    "SVG action/edge inventory drifted");
  const incident = edgeGroups.filter(g => title(g).split("->").includes(ACTION));
  require(same(incident.map(g => g.attributes.id).sort(),
    ["edge1198", "edge1199", "edge1200", "edge1201", "edge1203"]), "Unexpected target incidence");
  for (const [id, snapshot] of unchangedGroups)
    require(JSON.stringify(groupMap.get(id)) === snapshot, "Unrelated SVG subtree changed: " + id);

  // Native point geometry, deterministic cubic subdivision, and endpoint guards.
  const points = s => s.trim().split(/\s+/).map(p => {
    const q = p.split(",").map(Number);
    require(q.length === 2 && q.every(Number.isFinite), "Invalid SVG polygon point"); return q;
  });
  const shapes = new Map(nodeGroups.map(g => {
    require(!g.attributes.transform, "Unreviewed transformed node geometry");
    const e = findTag(g, "ellipse"); let s;
    if (e) {
      const a = e.attributes; s = {cx:+a.cx, cy:+a.cy, rx:+a.rx, ry:+a.ry, ellipse:true};
      require([s.cx,s.cy,s.rx,s.ry].every(Number.isFinite) && s.rx > 0 && s.ry > 0, "Invalid ellipse");
    } else {
      const p = points(findTag(g, "polygon").attributes.points),
        xs = p.map(v=>v[0]), ys = p.map(v=>v[1]);
      s = {cx:(Math.min(...xs)+Math.max(...xs))/2, cy:(Math.min(...ys)+Math.max(...ys))/2,
        rx:(Math.max(...xs)-Math.min(...xs))/2, ry:(Math.max(...ys)-Math.min(...ys))/2, ellipse:false};
    }
    return [g.attributes.id.slice(5), s];
  }));
  const targetShape = shapes.get(ACTION);
  require(same([targetShape.cx,targetShape.cy,targetShape.rx,targetShape.ry],
    [7570,-3862.07,115.68,27.32]), "Unexpected target placement/radii");
  for (const [id,s] of shapes) if (id !== ACTION)
    require(Math.abs(s.cx-targetShape.cx) >= s.rx+targetShape.rx ||
      Math.abs(s.cy-targetShape.cy) >= s.ry+targetShape.ry, "Target box overlaps: " + id);
  const curves = g => {
    let dx=0,dy=0;
    if (g.attributes.transform) {
      const m = /^translate\(\s*([-+\d.]+)[ ,]+([-+\d.]+)\s*\)$/.exec(g.attributes.transform);
      require(m, "Unsupported preserved-edge transform"); dx=+m[1]; dy=+m[2];
    }
    const d = findTag(g,"path").attributes.d;
    require(d.replace(/[MC]|[-+]?(?:\d*\.?\d+)(?:[eE][-+]?\d+)?|[\s,]+/g,"")==="",
      "Unsupported SVG route command");
    const t=d.match(/[MC]|[-+]?(?:\d*\.?\d+)(?:[eE][-+]?\d+)?/g);
    let i=0; require(t[i++]==="M","Expected initial route move");
    const point=()=>[Number(t[i++])+dx,Number(t[i++])+dy];
    let p=point(); require(t[i++]==="C","Expected cubic route");
    const result=[];
    while(i<t.length) {
      if(t[i]==="C")i++;
      const q=point(),r=point(),s=point();
      require([p,q,r,s].flat().every(Number.isFinite),"Invalid cubic route");
      result.push([p,q,r,s]);p=s;
    }
    const arrow=points(findTag(g,"polygon").attributes.points).map(([x,y])=>[x+dx,y+dy]);
    return {segments:result,arrow};
  };
  const midpoint=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2];
  const split=p=>{
    const a=midpoint(p[0],p[1]),b=midpoint(p[1],p[2]),c=midpoint(p[2],p[3]),
      d=midpoint(a,b),e=midpoint(b,c),f=midpoint(d,e);
    return [[p[0],a,d,f],[f,e,c,p[3]]];
  };
  const curveMayHit=(p,s,pad=0,depth=0)=>{
    const rx=s.rx+pad,ry=s.ry+pad;
    const q=p.map(([x,y])=>[(x-s.cx)/rx,(y-s.cy)/ry]);
    const xs=q.map(v=>v[0]),ys=q.map(v=>v[1]),
      left=Math.min(...xs),right=Math.max(...xs),top=Math.min(...ys),bottom=Math.max(...ys);
    if(left>1||right< -1||top>1||bottom< -1)return false;
    if(s.ellipse){
      const x=left>0?left:right<0?right:0,y=top>0?top:bottom<0?bottom:0;
      if(x*x+y*y>1)return false;
      if(q[0][0]**2+q[0][1]**2<=1||q[3][0]**2+q[3][1]**2<=1)return true;
    } else if ((Math.abs(q[0][0])<=1&&Math.abs(q[0][1])<=1)||
      (Math.abs(q[3][0])<=1&&Math.abs(q[3][1])<=1))return true;
    if(depth>=20)return true; // unresolved contact fails conservatively
    const [a,b]=split(p);
    return curveMayHit(a,s,pad,depth+1)||curveMayHit(b,s,pad,depth+1);
  };
  const line=(a,b)=>[a,[(2*a[0]+b[0])/3,(2*a[1]+b[1])/3],
    [(a[0]+2*b[0])/3,(a[1]+2*b[1])/3],b];
  const routeParts=r=>r.segments.concat(r.arrow.slice(1).map((p,i)=>line(r.arrow[i],p)));
  for(const g of incident){
    const [from,to]=title(g).split("->"),r=curves(g);
    for(const p of r.segments)require(p.every((v,i)=>i===0||v[1]>=p[i-1][1]),
      "Changed route is not downward: "+g.attributes.id);
    for(const [s,p] of [[shapes.get(from),r.segments[0][0]],[shapes.get(to),r.arrow[1]]])
      require(s.ellipse && Math.abs(((p[0]-s.cx)/s.rx)**2+((p[1]-s.cy)/s.ry)**2-1)<1e-5,
        "Changed route endpoint detached: "+g.attributes.id);
    for(const [id,s]of shapes)if(id!==from&&id!==to)
      require(!routeParts(r).some(p=>curveMayHit(p,s,2)),
        "Changed route within 2pt of a nonincident node: "+g.attributes.id+" / "+id);
  }
  const preservedUnderpasses=edgeGroups.filter(g=>!changedIDs.has(g.attributes.id) &&
    routeParts(curves(g)).some(p=>curveMayHit(p,targetShape)))
    .map(g=>({id:g.attributes.id,title:title(g)}));

  target.needs = [...correctedNeeds];
  frozenTarget[0].needs = [...correctedNeeds];
  target.status = "proved";
  target.files = [...target.files, ...ORIGINS.map(sourcePath), sourcePath(AUDIT)];
  target.evidence = "The original labelled class is locally constant on every native fibre of all nine required PaperContinuation constructors at the same retained regular member. Compact branches use the literal polygonClass; moving branches use the installed retainedK_coefficientClass with the original full chord endpoints and boundary tracks. Main.paperClassLocallyConstant_of_same_regularMember proves this before index restriction, and Consumer.exists_original_regular_parameter_with_class_constancy uses the original regularity selector once. Consumer.original_fixedPair_indexOne_fibre and Consumer.original_selected_moving_indexOne_fibre restrict to index one of the actual retained fixed-state derivative. Fresh hosted checks of all ten roots, the exhaustive nine-origin Std3 audit, and independent original-contract/evidence acceptance are recorded in " + input.acceptancePath.slice(bp.length) + ".";
  require(new Set(target.files).size===target.files.length,"Duplicated cited proof source");

  const visited=new Set(),active=new Set();
  const dfs=id=>{
    require(byId.has(id)&&!active.has(id),"Missing dependency/cycle: "+id);
    if(visited.has(id))return;
    active.add(id);for(const d of byId.get(id).needs)dfs(d);active.delete(id);visited.add(id);
  };
  dfs(milestones.meta.proofRoot);
  require(visited.size===byId.size,"Updated graph lost the chosen full-proof closure");
  const expectedEdges=milestones.nodes.flatMap(n=>n.needs.map(d=>d+"->"+n.id)).sort();
  require(new Set(expectedEdges).size===lock.edges && same(expectedEdges,edgeGroups.map(title).sort()),
    "Updated dependency/edge inventory mismatch");
  const panelOf=new Map(),areaOf=new Map();
  for(const area of areas.areas)for(const panel of area.panels)for(const id of panel.nodeIds){
    require(!panelOf.has(id),"Duplicate visual membership");panelOf.set(id,panel.id);areaOf.set(id,area.id);
  }
  require(panelOf.size===byId.size&&[...byId.keys()].every(k=>panelOf.has(k)),
    "Visual area inventory mismatch");
  for(const [id,s]of shapes)
    require(groupMap.get("node-"+id).attributes["data-area-id"]===areaOf.get(id),"Changed visual area");
  for(const g of edgeGroups){
    const [from,to]=title(g).split("->");
    if(panelOf.get(from)===panelOf.get(to))
      require(shapes.get(from).cy<shapes.get(to).cy,"Same-panel ordering failed: "+title(g));
  }
  require(same(structure(),frozen),"Updated frozen/milestone structures differ");

  const currentReview=audit.activeContracts[ACTION];
  const findLine=(path,name)=>{
    const re=new RegExp("^\\s*(?:(?:noncomputable|protected)\\s+)*(?:def|theorem)\\s+"+name+"(?:\\s|$)");
    const found=input.ownedSources[path].split("\n").map((s,i)=>re.test(s)?i+1:0).filter(Boolean);
    require(found.length===1,"Expected one exact declaration: "+path+" / "+name);return found[0];
  };
  const mainPath=sourcePath(NEW+"Main"),consumerPath=sourcePath(NEW+"Consumer");
  const checks=[
    [mainPath,NEW+"paperClassLocallyConstant_of_same_regularMember","proof",
      "Original PaperFamilyRegular at the same retained parameter and weight; all nine required PaperContinuation constructors and their literal labelled class."],
    [consumerPath,NEW+"Consumer.HasRetainedIndexOneWitness","statement",
      "Every original represented-state clause of NativeRegularAt, with index one for the same literal retained fixed-state derivative."],
    [consumerPath,NEW+"Consumer.original_fixedPair_indexOne_fibre","proof",
      "The same full input/output chords, original fixed boundary supports and actual native topology; restrict the proved original polygonClass to its retained derivative index-one subspace."],
    [consumerPath,NEW+"Consumer.exists_original_regular_parameter_with_class_constancy","proof",
      "OriginalPacketCylindricalWeight, the original countable family fixed in advance, and the original nonempty open parameter set; one invocation of the accepted original regularity selector."],
    [consumerPath,NEW+"Consumer.original_selected_moving_indexOne_fibre","proof",
      "Original selected moving family, regularityMoving lower/upper branes and MovingJet feature space; literal retainedK_coefficientClass on the same represented derivative index-one fibre."],
    [consumerPath,NEW+"Consumer.original_selected_moving_full_readback","proof",
      "Exact original compactified map, both full chord paths and continuation density; the installed coefficient view retains the analytic witness."]
  ];
  currentReview.nodeSha256=digest(target);
  currentReview.reviewBasis.push(SCOPE);
  for(const [path,declaration,role,materialHypotheses]of checks)
    currentReview.sourceChecks.push({path,declaration,line:findLine(path,declaration.split(".").pop()),
      materialHypotheses,role});
  require(same(currentReview.sourceChecks.slice(0,2),oldReview.sourceChecks),
    "Original two statement-source checks were altered");
  for(const [path,h]of Object.entries(sourceHashes)){
    require(audit.sourceSha256[path]===undefined||audit.sourceSha256[path]===h,
      "Conflicting existing source fingerprint: "+path);
    audit.sourceSha256[path]=h;
  }
  audit.statusCounts=counts(milestones.nodes);
  for(const [path,text]of [[input.acceptancePath,input.acceptanceText],
    [input.manifestPath,input.manifestText],[input.reviewPath,input.mathematicalReviewText]]){
    const relative=path.slice(bp.length),h=hash(text);
    require(audit.reviewFiles[relative]===undefined||audit.reviewFiles[relative]===h,
      "Conflicting existing evidence fingerprint: "+relative);
    audit.reviewFiles[relative]=h;
  }
  audit[SCOPE]={
    date:input.date,action:ACTION,statusChange:"open -> proved",
    proofSourceCommit:acceptance.source_commit,proofIntegrationBase:acceptance.integration_base,
    integrationInputCommit:input.integrationCommit,
    acceptance:input.acceptancePath.slice(bp.length),acceptanceSha256:authority.acceptanceSha256,
    producerManifest:input.manifestPath.slice(bp.length),producerManifestSha256:authority.manifestSha256,
    mathematicalReview:input.reviewPath.slice(bp.length),mathematicalReviewSha256:authority.reviewSha256,
    originalAction:"evidence/continuation-class-constancy-577a/original-action.json",
    originalActionSha256:acceptance.mathematical_review.original_action_sha256,
    officialRun:clone(acceptance.official_run),artifact:clone(acceptance.artifact),
    independentCheckerSha256:acceptance.independent_checker_sha256,
    freshRoots:10,freshOutputCompanions:60,actualOriginModules:9,
    requiredPublicHeads:23,requiredTheorems:19,requiredDefinitions:4,
    auditTotals:clone(ea.totals),sourceSha256:sourceHashes,
    sourcePreservation:"All ten integration sources equal the independently accepted packet byte-for-byte. The proof source and integration input commits are recorded separately; this does not claim a fresh whole-integration or whole-project Lean build.",
    sixExistingOriginsReusedUnchanged:ORIGINS.slice(0,6),
    dependencyReplacement:{removed:originalNeeds[3],added:correctedNeeds[3],
      reason:"The local-constancy theorem uses the already available fixed-K installed-label inclusion and the actual retained regularity selector; it does not consume the broad relative-homotopy moving-label-family action."},
    statusCountsBefore:beforeCounts,statusCountsAfter:clone(audit.statusCounts),
    layout:{savedPatch:"evidence/continuation-class-constancy-577a/layout/exact-changes.json",
      savedPatchSha256:PATCH_SHA,nodeMove:{id:ACTION,before:[7516.7,-4089.18],after:[7570,-3862.07]},
      changedEdgeIds:["edge1198","edge1199","edge1200","edge1201","edge1203"],
      changedJsonPaths:25,preservedNodeSubtrees:lock.nodes-1,preservedEdgeSubtrees:lock.edges-5,
      preservedEdgeUnderpassesAtNewPosition:preservedUnderpasses,
      allOtherLayoutSubtreesPreserved:true},
    statementAndAssumptionsPreserved:true,nodesAdded:0,nodesRemoved:0,
    arrowsAdded:1,arrowsRemoved:1,
    scope:"Original paper-facing class local constancy only; no compactification, energy estimate, count identity, relative-family construction, geometric index comparison or full Jain theorem is promoted.",
    normalBlueprintBuildRequired:true
  };
  require(same(Object.fromEntries(Object.entries(target).filter(([k])=>!["status","needs","files","evidence"].includes(k))),
    Object.fromEntries(Object.entries(original).filter(([k])=>!["status","needs","files","evidence"].includes(k)))),
    "Original title/statement/assumptions or other invariant fields changed");
  for(const n of milestones.nodes)require(audit.activeContracts[n.id].nodeSha256===digest(n),
    "Final source-review digest mismatch: "+n.id);

  lock.reason += " Bounded continuation-class local-constancy correction after independent acceptance: replace only the broad moving-label prerequisite with continuation-regularity, preserving the original action statement and assumptions. Move only this target by (+53.30,+227.11) and reroute its five incident edges. Every other node/edge subtree, visual area, panel and viewport is preserved. Proof evidence is recorded separately in " + input.acceptancePath.slice(bp.length) + ".";
  const frozenText=json(frozen),layoutText=json(layout);
  lock.files["frozen.json"]=hash(frozenText);lock.files["frozen_layout.json"]=hash(layoutText);
  require(lock.files["layout_areas.json"]===hash(input.blueprintTexts[bp+"layout_areas.json"]),
    "Unchanged visual-area digest drifted");
  const files={
    [bp+"milestones.json"]:json(milestones),[bp+"frozen.json"]:frozenText,
    [bp+"frozen_layout.json"]:layoutText,[bp+"frozen.lock.json"]:json(lock),[auditPath]:json(audit)
  };
  return {
    files,
    evidenceFiles:{[input.acceptancePath]:input.acceptanceText,[input.manifestPath]:input.manifestText,
      [input.reviewPath]:input.mathematicalReviewText},
    diagnostics:{
      integrationInputCommit:input.integrationCommit,acceptedProofCommit:acceptance.source_commit,
      action:ACTION,previousActionDigest:ORIGINAL_DIGEST,updatedActionDigest:currentReview.nodeSha256,
      activeNodes:lock.nodes,activeEdges:lock.edges,beforeCounts,afterCounts:audit.statusCounts,
      preservedOriginalSourceChecks:2,appendedSourceChecks:checks.length,newSourceFingerprints:SOURCES.length,
      layoutChangedJsonPaths:25,layoutChangedNodes:1,layoutChangedEdges:5,
      preservedNodeSubtrees:lock.nodes-1,preservedEdgeSubtrees:lock.edges-5,
      preservedEdgeUnderpassesAtNewPosition:preservedUnderpasses,
      dagAndFullProofClosure:true,allSamePanelOrdering:true,targetBoxClear:true,
      fiveRoutesHave2PtNonincidentNodeClearance:true,allChangedEndpointsAttached:true,
      sourceHashes,
      proposedFileHashes:Object.fromEntries(Object.entries(files).map(([p,t])=>[p,hash(t)])),
      sourceAuditDigestAlgorithm:"Python json.dumps(record, ensure_ascii=False, sort_keys=True), default separators, no newline",
      normalBlueprintBuildRequired:true,noGitOrFilesystemMutation:true
    }
  };
}
