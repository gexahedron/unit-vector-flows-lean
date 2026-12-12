function independentlyCheckCompactGeometry35Fresh(raw, inventory, sourceChecks, compilerStepConclusion, expectedSourceCommit) {
  const must = (ok, message) => { if (!ok) throw Error(message); };
  const marker = "CONTINUATION_LEVEL_CLASS_COMPACT_GEOMETRY_B88D";
  const audit = "JainFirst.Unconditional.ContinuationLevelClass.ConservationCompactGeometryB88dAudit";
  const materialNames = [
    "JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.refineOriginal",
    "JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.ParentExteriorJunctions"
  ];
  const allowed = ["propext", "Classical.choice", "Quot.sound"];
  const kinds = ["definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"];
  const normalKind = k => k === "def" || k === "abbrev" ? "definition" : k;
  const sameSet = (a,b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && new Set(a).size === a.length &&
    new Set(b).size === b.length && a.every(x => b.includes(x));
  const count = x => {
    must(typeof x === "string" && /^(?:0|[1-9]\d*)$/.test(x), "Malformed decimal count");
    const n = Number(x); must(Number.isSafeInteger(n), "Unsafe count"); return n;
  };
  const fingerprint = x => must(typeof x === "string" &&
    /^(?:0|[1-9]\d*)$/.test(x) && BigInt(x) <= 18446744073709551615n,
    "Fingerprint is not a lossless UInt64 decimal string");
  const fullText = (x, label) => must(typeof x === "string" && x.trim().length > 0 &&
    !x.includes("⋯"), "Missing or truncated " + label);
  const axioms = xs => must(Array.isArray(xs) && new Set(xs).size === xs.length &&
    xs.every(x => allowed.includes(x)), "Unexpected or duplicate recursive axiom");
  // Preserve every JSON numeric token as its exact spelling; reject duplicate keys.
  const decodePrefix = text => {
    let p = 0;
    const ws = () => { while (/\s/.test(text[p] || "") && p < text.length) p++; };
    const string = () => {
      const start = p++; let escaped = false;
      while (p < text.length) {
        const c = text[p++];
        if (escaped) { escaped = false; continue; }
        if (c === "\\") { escaped = true; continue; }
        if (c === '"') return JSON.parse(text.slice(start,p));
      }
      throw Error("Unterminated JSON string");
    };
    const value = () => {
      ws(); const c = text[p];
      if (c === '"') return string();
      if (c === "{") {
        p++; ws(); const o = Object.create(null);
        if (text[p] === "}") { p++; return o; }
        while (true) {
          ws(); must(text[p] === '"', "Malformed JSON object key");
          const key = string(); must(!Object.hasOwn(o,key), "Duplicate JSON key");
          ws(); must(text[p++] === ":", "Malformed JSON colon"); o[key] = value(); ws();
          const sep = text[p++]; if (sep === "}") return o;
          must(sep === ",", "Malformed JSON object separator");
        }
      }
      if (c === "[") {
        p++; ws(); const a = []; if (text[p] === "]") { p++; return a; }
        while (true) {
          a.push(value()); ws(); const sep = text[p++]; if (sep === "]") return a;
          must(sep === ",", "Malformed JSON array separator");
        }
      }
      for (const [token,v] of [["true",true],["false",false],["null",null]]) {
        if (text.slice(p,p+token.length) === token) { p += token.length; return v; }
      }
      const n = text.slice(p).match(/^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/);
      must(n, "Malformed JSON value"); p += n[0].length; return n[0];
    };
    const result = value(); ws(); return {value:result,end:p};
  };
  const decode = text => {
    const r = decodePrefix(text); must(r.end === text.length, "Trailing JSON text"); return r.value;
  };
  must(compilerStepConclusion === "success", "The compiler step did not succeed");
  must(typeof raw === "string" && raw.length > 0, "Missing complete terminal raw");
  must(typeof expectedSourceCommit === "string" && /^[a-f0-9]{40}$/.test(expectedSourceCommit),
    "Missing independently bound executed commit");
  must(inventory && Array.isArray(inventory.modules) && Array.isArray(inventory.required_public_heads),
    "Missing immutable source inventory");
  const modules = inventory.modules, owners = modules.map(m => m.module);
  must(owners.length === 35 && new Set(owners).size === 35, "Wrong 35-owner source inventory");
  const publicRows = inventory.required_public_heads;
  must(publicRows.length === 46, "Wrong 46-public source inventory");
  const required = new Map();
  for (const r of publicRows) {
    must(typeof r.name === "string" && !required.has(r.name) && owners.includes(r.owner),
      "Duplicate public name or unknown owner");
    const kind = normalKind(r.kind);
    must(kind === "theorem" || kind === "definition", "Unexpected required declaration kind");
    required.set(r.name,{module:r.owner,kind});
  }
  must([...required.values()].filter(r => r.kind === "theorem").length === 44 &&
    [...required.values()].filter(r => r.kind === "definition").length === 2,
    "Required inventory is not 44 theorems and 2 definitions");
  const material = inventory.material_contract_definitions;
  must(Array.isArray(material) && sameSet(material.map(r => r.name),materialNames),
    "Missing or substituted material definition inventory");
  for (const c of material) {
    const p = required.get(c.name);
    must(p && p.kind === "definition" && p.module === c.owner && normalKind(c.kind) === "definition" &&
      c.material_body_required === true, "Material definition has wrong source binding");
    fullText(c.source_declaration,"source material declaration");
  }
  const privateExpected = {
    owner:"JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedRootPacket",
    name:"JainFirst.Unconditional.ContinuationBubbles.compact_mixed_cast_domain_mark",
    short_name:"compact_mixed_cast_domain_mark",kind:"theorem"
  };
  const sourcePrivate = inventory.explicit_private_declarations;
  must(Array.isArray(sourcePrivate) && sourcePrivate.length === 1,
    "Missing or changed authored private source inventory");
  must(sourcePrivate[0].owner === privateExpected.owner &&
    sourcePrivate[0].short_name === privateExpected.short_name &&
    normalKind(sourcePrivate[0].kind) === privateExpected.kind,
    "Authored private source identity differs");
  fullText(sourcePrivate[0].source_declaration,"authored private source declaration");
  must(sourcePrivate[0].source_declaration.startsWith("private theorem " + privateExpected.short_name),
    "Authored private source declaration differs");
  const expectedRoots = [...owners,audit], pathOf = m => m.replaceAll(".","/") + ".lean";
  must(sourceChecks && sameSet(Object.keys(sourceChecks),expectedRoots),
    "Executed source checks must contain exactly the 36 expected roots");
  for (const m of modules) {
    must(m.path === pathOf(m.module) && /^[a-f0-9]{40}$/.test(m.sha) &&
      /^[a-f0-9]{64}$/.test(m.source_sha256), "Malformed owner source identity");
    must(sameSet(m.publicHeads,publicRows.filter(r => r.owner === m.module).map(r => r.name)),
      "Owner source public-head list differs");
    const c = sourceChecks[m.module];
    must(c && c.blob_sha === m.sha && c.sha256 === m.source_sha256,
      "Executed owner bytes differ from inventory: " + m.module);
  }
  for (const m of expectedRoots) {
    const c = sourceChecks[m];
    must(c && /^[a-f0-9]{40}$/.test(c.blob_sha) && /^[a-f0-9]{64}$/.test(c.sha256),
      "Missing executed source blob/hash: " + m);
    if (c.source_commit !== undefined) must(c.source_commit === expectedSourceCommit,
      "Executed source-check commit differs: " + m);
  }
  const lines = raw.replace(/^\uFEFF/,"").replace(/\x1b\[[0-9;]*m/g,"")
    .split(/\r?\n/).map(x => x.replace(/^\d{4}-\d\d-\d\dT\S+Z\s+/,""));
  const starts = lines.flatMap((x,i) => /^\+ lake env /.test(x) &&
    /(?:^|\s)_strict(?:\s|$)/.test(x) ? [i] : []);
  must(starts.length === 1, "Expected exactly one actual strict driver");
  const start = starts[0];
  let end = lines.findIndex((x,i) => i > start && x.startsWith("##[group]Run "));
  if (end < 0) end = lines.length;
  const phase = lines.slice(start+1,end);
  const plans = [];
  for (let i = 0; i < start; i++) {
    if (lines[i].trim() !== "{") continue;
    try {
      const rest = lines.slice(i,start).join("\n"), r = decodePrefix(rest), p = r.value;
      if (p && typeof p === "object" && Object.hasOwn(p,"source_commit") &&
          Object.hasOwn(p,"roots") && Object.hasOwn(p,"source_sha256")) {
        plans.push({value:p,start:i,end:i+rest.slice(0,r.end).split("\n").length-1});
      }
    } catch (_) { /* Non-plan log text cannot supply a plan. */ }
  }
  must(plans.length === 1, "Expected one complete logged source plan before strict execution");
  const plan = plans[0].value;
  must(plan.source_commit === expectedSourceCommit, "Logged executed commit differs");
  must(sameSet(plan.roots,expectedRoots) && sameSet(Object.keys(plan.source_sha256),expectedRoots),
    "Logged plan root/hash inventory differs");
  must(sameSet(plan.audits,[audit]), "Logged plan audit root differs");
  for (const m of expectedRoots) must(plan.source_sha256[m] === sourceChecks[m].sha256,
    "Logged plan source hash differs: " + m);
  const driverTokens = lines[start].slice(2).trim().split(/\s+/);
  const arg = (tokens,flag) => {
    const indexes = tokens.flatMap((x,i) => x === flag ? [i] : []);
    must(indexes.length === 1 && indexes[0]+1 < tokens.length, "Missing/duplicate argument " + flag);
    return tokens[indexes[0]+1];
  };
  const repo = arg(driverTokens,"--repo"), runDir = arg(driverTokens,"--run");
  must(repo.startsWith("/") && runDir.startsWith(repo + "/.lean-ci/runs/") &&
    arg(driverTokens,"--plan") === runDir + "/plan.json", "Unexpected strict driver namespace");
  const commands = phase.flatMap((line,i) => line.startsWith("+ ") ? [{line,index:start+1+i}] : []);
  must(commands.length === 36, "Wrong number of actual fresh compiler commands");
  const seen = new Set(), invocations = [];
  let leanBinary;
  for (const c of commands) {
    const tokens = c.line.slice(2).trim().split(/\s+/), exe = tokens[0];
    must(exe.startsWith(repo+"/.lean-ci/toolchains/") && exe.endsWith("/bin/lean"),
      "Non-approved command in strict phase");
    if (leanBinary === undefined) leanBinary = exe;
    must(exe === leanBinary, "Strict compiler binary changed within phase");
    must(tokens.filter(x => x.startsWith("-DwarningAsError=")).length === 1 &&
      tokens.includes("-DwarningAsError=true"), "Missing/overridden strict warning flag");
    const source = tokens.at(-1), m = expectedRoots.find(m => source === repo + "/" + pathOf(m));
    must(m && !seen.has(m), "Unexpected or duplicate actual compiler source");
    seen.add(m);
    const o = arg(tokens,"-o"), i = arg(tokens,"-i");
    must(o === runDir+"/strict/"+pathOf(m).replace(/\.lean$/,".olean") &&
      i === runDir+"/strict/"+pathOf(m).replace(/\.lean$/,".ilean"),
      "Object/interface output is not the exact fresh namespace");
    invocations.push({module:m,source,olean:o,ilean:i,command:c.line,line:c.index+1});
  }
  must(sameSet([...seen],expectedRoots) && invocations.at(-1).module === audit,
    "Incomplete fresh compile set or audit executed before its owners");
  const auditLine = invocations.at(-1).line;
  const groups = {PUBLIC:[],CONTRACT:[],AXIOMS:[],ORIGIN:[],TOTAL:[]}, records = [];
  const escaped = marker.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
  const rx = new RegExp("^(?:info: \\S+\\.lean:\\d+:\\d+: )?" + escaped +
    "_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (\\{.*\\})$");
  for (let i = start+1; i < end; i++) {
    const line = lines[i], match = line.match(rx);
    if (match) {
      must(i+1 > auditLine, "Audit row preceded the actual fresh audit invocation");
      const v = decode(match[2]);
      groups[match[1]].push(v); records.push({kind:match[1],line:i+1,json:match[2],value:v});
      continue;
    }
    must(!line.includes(marker), "Malformed or unrecognized audit record");
    must(!/^(?:error:|warning:|fatal:|##\[(?:error|warning)\]|::(?:error|warning)::)/.test(line) &&
      !/^\S+\.lean:\d+:\d+: (?:error|warning):/.test(line) &&
      !/Unexpected .*axiom|unsolved goals|declaration uses 'sorry'/.test(line),
      "Compiler diagnostic in strict phase");
  }
  must(groups.PUBLIC.length === 46 && groups.CONTRACT.length === 2 &&
    groups.ORIGIN.length === 35 && groups.TOTAL.length === 1,
    "Wrong fresh public/material/origin/total record counts");
  must(records.at(-1)?.kind === "TOTAL", "Fresh audit did not end with TOTAL");
  const all = new Map(), perOwner = new Map(owners.map(o => [o,[]]));
  for (const a of groups.AXIOMS) {
    must(typeof a.name === "string" && a.name.length > 0 && !all.has(a.name),
      "Missing/duplicate actual-origin declaration");
    must(perOwner.has(a.module) && kinds.includes(a.kind), "Unknown actual origin/kind or new axiom");
    must(typeof a.private === "boolean" && typeof a.exported === "boolean" &&
      typeof a.required_public === "boolean", "Malformed actual-origin visibility flags");
    fullText(a.type,"actual-origin type"); fingerprint(a.type_fingerprint); axioms(a.axioms);
    must(a.required_public === required.has(a.name), "Actual required-public flag differs");
    all.set(a.name,a); perOwner.get(a.module).push(a);
  }
  const privatePrefix = "_private." + privateExpected.owner + ".";
  const privateMatches = groups.AXIOMS.filter(row => {
    if (row.module !== privateExpected.owner || !row.name.startsWith(privatePrefix)) return false;
    const suffix = row.name.slice(privatePrefix.length), dot = suffix.indexOf(".");
    return dot > 0 && /^(?:0|[1-9]\d*)$/.test(suffix.slice(0,dot)) &&
      suffix.slice(dot+1) === privateExpected.name;
  });
  must(privateMatches.length === 1, "Authored private type is absent or ambiguous");
  const privateRow = privateMatches[0];
  must(privateRow.private && !privateRow.required_public && privateRow.kind === privateExpected.kind,
    "Authored private visibility or kind differs");
  if (privateRow.user_name !== undefined) must(privateRow.user_name === privateExpected.name,
    "Authored private logical name tag differs");
  const publics = new Map();
  for (const p of groups.PUBLIC) {
    const e = required.get(p.name), a = all.get(p.name);
    must(e && !publics.has(p.name), "Unexpected/duplicate public record");
    must(p.module === e.module && p.kind === e.kind, "Public source owner/kind differs");
    must(a && !a.private && a.exported && a.required_public, "Required head not actually exported");
    fullText(p.type,"public type"); fingerprint(p.type_fingerprint);
    must(Array.isArray(p.level_parameters) && p.level_parameters.every(x => typeof x === "string") &&
      new Set(p.level_parameters).size === p.level_parameters.length, "Malformed universe inventory");
    must(p.type === a.type && p.type_fingerprint === a.type_fingerprint &&
      p.module === a.module && p.kind === a.kind, "PUBLIC/AXIOMS type or source mismatch");
    publics.set(p.name,p);
  }
  must(publics.size === required.size, "Missing required public head");
  const contracts = new Map();
  for (const c of groups.CONTRACT) {
    must(materialNames.includes(c.name) && !contracts.has(c.name), "Unexpected/duplicate material body");
    const p = publics.get(c.name), a = all.get(c.name), e = required.get(c.name);
    must(p && a && e && p.kind === "definition" && a.kind === "definition" &&
      c.module === e.module && c.module === p.module && c.module === a.module,
      "Material body does not bind the same public actual-origin definition");
    fullText(c.body,"material definition body"); fingerprint(c.body_fingerprint);
    if (c.type !== undefined) must(c.type === p.type, "Material type differs");
    if (c.type_fingerprint !== undefined) must(c.type_fingerprint === p.type_fingerprint,
      "Material type fingerprint differs");
    if (c.kind !== undefined) must(c.kind === "definition", "Material kind differs");
    contracts.set(c.name,{...c,type:p.type,type_fingerprint:p.type_fingerprint,
      level_parameters:p.level_parameters,axioms:a.axioms,private:a.private,exported:a.exported});
  }
  must(sameSet([...contracts.keys()],materialNames), "Incomplete material-body coverage");
  const checkSummary = (s,rows,req) => {
    must(count(s.declarations) === rows.length &&
      count(s.private) === rows.filter(r => r.private).length &&
      count(s.exported) === rows.filter(r => r.exported).length, "Origin visibility/count mismatch");
    must(count(s.required_public) === req.length &&
      count(s.required_theorems) === req.filter(r => r.kind === "theorem").length &&
      count(s.required_definitions) === req.filter(r => r.kind === "definition").length &&
      count(s.required_inductives) === 0, "Required summary count mismatch");
    axioms(s.distinct_axioms);
    const actual = [...new Set(rows.flatMap(r => r.axioms))];
    must(sameSet(s.distinct_axioms,actual), "Recursive axiom union mismatch"); return actual;
  };
  const seenOwners = new Set(), union = new Set();
  for (const o of groups.ORIGIN) {
    must(perOwner.has(o.module) && !seenOwners.has(o.module), "Unexpected/duplicate ORIGIN record");
    seenOwners.add(o.module); const rows = perOwner.get(o.module);
    must(rows.length > 0, "Empty actual-origin module");
    const req = [...required.values()].filter(r => r.module === o.module);
    checkSummary(o,rows,req).forEach(a => union.add(a));
  }
  must(sameSet([...seenOwners],owners), "Incomplete actual-origin module coverage");
  const total = groups.TOTAL[0];
  must(count(total.modules) === 35 && sameSet(total.allowed_axioms,allowed), "Wrong global scope/axioms");
  checkSummary(total,groups.AXIOMS,[...required.values()]);
  must(sameSet(total.distinct_axioms,[...union]), "Global/per-origin axiom unions differ");
  return {
    schema:"independent-compact-geometry35-fresh-validation-v1",verdict:"PASS",
    source_commit:expectedSourceCommit,phase_lines:[start+1,end],
    plan_lines:[plans[0].start+1,plans[0].end+1],plan,strict_directory:runDir,lean_binary:leanBinary,
    invocations,counts:Object.fromEntries(Object.entries(groups).map(([k,v]) => [k,v.length])),
    total,groups,records,material_contracts:[...contracts.values()],
    named_private_declarations:[{...privateRow,source_name:privateExpected.name}],
    extra_exported:groups.AXIOMS.filter(r => r.exported && !r.required_public),
    numeric_encoding:"Every JSON number is preserved as its exact decimal spelling; fingerprints are UInt64-checked strings.",
    scope:"Structural execution/source/origin/material completeness only; full type/body semantic review remains separate."
  };
}
