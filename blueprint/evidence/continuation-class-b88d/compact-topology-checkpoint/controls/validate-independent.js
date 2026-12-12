function independentlyCheckCompactTopology15Fresh(raw, inventory, sourceChecks, compilerStepConclusion, expectedSourceCommit) {
  const must = (ok, message) => { if (!ok) throw Error(message); };
  const marker = "CONTINUATION_LEVEL_CLASS_COMPACT_TOPOLOGY_B88D";
  const audit = "JainFirst.Unconditional.ContinuationLevelClass.ConservationCompactTopologyB88dAudit";
  const materialNames = [
    "JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare",
    "JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelChords",
    "JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelCoordinate",
    "JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelContinuationPiece",
    "JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.sameFullPaths",
    "JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.RootExteriorJunctions",
    "JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassConservationFor"
  ];
  const allowed = ["propext", "Classical.choice", "Quot.sound"];
  const kinds = ["definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"];
  const normalKind = k => k === "def" || k === "abbrev" || k === "defnInfo" ? "definition" : k === "thmInfo" ? "theorem" : k;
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
  must(inventory && Array.isArray(inventory.owners) && Array.isArray(inventory.required_public),
    "Missing immutable topology source inventory");
  const hashSource = (function () {
  const utf8Bytes = function utf8Bytes(s){let n=0;for(const ch of s){const c=ch.codePointAt(0);n+=c<0x80?1:c<0x800?2:c<0x10000?3:4;}const b=new Uint8Array(n);let i=0;for(const ch of s){const c=ch.codePointAt(0);if(c<0x80)b[i++]=c;else if(c<0x800){b[i++]=0xc0|(c>>>6);b[i++]=0x80|(c&63);}else if(c<0x10000){b[i++]=0xe0|(c>>>12);b[i++]=0x80|((c>>>6)&63);b[i++]=0x80|(c&63);}else{b[i++]=0xf0|(c>>>18);b[i++]=0x80|((c>>>12)&63);b[i++]=0x80|((c>>>6)&63);b[i++]=0x80|(c&63);}}return b;};
  const sha256BytesHex = function sha256BytesHex(bytes) {
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const n=bytes.length,len=Math.ceil((n+9)/64)*64,b=new Uint8Array(len); b.set(bytes); b[n]=0x80;
  const bitHi=Math.floor(n*8/4294967296),bitLo=(n*8)>>>0;
  for(let i=0;i<4;i++){b[len-8+i]=(bitHi>>>(24-8*i))&255;b[len-4+i]=(bitLo>>>(24-8*i))&255;}
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],W=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<len;off+=64){
    for(let i=0;i<16;i++){const j=off+4*i;W[i]=((b[j]<<24)|(b[j+1]<<16)|(b[j+2]<<8)|b[j+3])>>>0;}
    for(let i=16;i<64;i++){const s0=ror(W[i-15],7)^ror(W[i-15],18)^(W[i-15]>>>3),s1=ror(W[i-2],17)^ror(W[i-2],19)^(W[i-2]>>>10);W[i]=(W[i-16]+s0+W[i-7]+s1)>>>0;}
    let [a,b0,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const S1=ror(e,6)^ror(e,11)^ror(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+W[i])>>>0;
      const S0=ror(a,2)^ror(a,13)^ror(a,22),maj=(a&b0)^(a&c)^(b0&c),t2=(S0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b0;b0=a;a=(t1+t2)>>>0;
    }
    const v=[a,b0,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
};
  return function sha256Utf8(text) { return sha256BytesHex(utf8Bytes(text)); };
})();
  const modules = inventory.owners, owners = modules.map(m => m.module);
  must(owners.length === 15 && new Set(owners).size === 15, "Wrong 15-owner source inventory");
  const publicRows = modules.flatMap(m => m.public_declarations.map(d => ({...d,owner:m.module})));
  must(publicRows.length === 45 && inventory.required_public.length === 45,
    "Wrong 45-public source inventory");
  const required = new Map();
  for (const r of publicRows) {
    must(typeof r.name === "string" && !required.has(r.name) && owners.includes(r.owner) &&
      r.visibility === "public", "Duplicate public name or wrong source visibility/owner");
    const kind = normalKind(r.expected_lean_kind);
    must(kind === "theorem" || kind === "definition", "Unexpected required declaration kind");
    must(normalKind(r.source_kind) === kind, "Source declaration kind differs");
    required.set(r.name,{module:r.owner,kind});
  }
  must([...required.values()].filter(r => r.kind === "theorem").length === 39 &&
    [...required.values()].filter(r => r.kind === "definition").length === 6 &&
    publicRows.filter(r => r.source_kind === "def").length === 4 &&
    publicRows.filter(r => r.source_kind === "abbrev").length === 2,
    "Required inventory is not 39 theorems, 4 defs and 2 Prop abbreviations");
  must(sameSet(inventory.required_public.map(r => r.name),[...required.keys()]) &&
    inventory.required_public.every(r => normalKind(r.kind) === required.get(r.name).kind),
    "Top-level public inventory differs from owner declarations");
  const privateRows = modules.flatMap(m => m.private_declarations.map(d => ({...d,owner:m.module})));
  const privateSpecs = inventory.private_named_type_obligations;
  must(privateRows.length === 14 && Array.isArray(privateSpecs) && privateSpecs.length === 14 &&
    privateRows.filter(r => r.source_kind === "theorem").length === 13 &&
    privateRows.filter(r => r.source_kind === "def").length === 1,
    "Wrong authored private declaration inventory");
  const privateKey = r => r.owner + "::" + (r.user_name || r.name);
  must(sameSet(privateSpecs.map(privateKey),privateRows.map(privateKey)) &&
    privateSpecs.every(s => privateRows.some(r => privateKey(r) === privateKey(s) &&
      r.visibility === "private" && normalKind(r.expected_lean_kind) === normalKind(s.kind))),
    "Private type obligations differ from source declarations");
  must(Array.isArray(inventory.generated_state_obligations) &&
    inventory.generated_state_obligations.length === 0, "Unexpected generated state obligation");
  const material = inventory.material_body_obligations;
  must(Array.isArray(material) && sameSet(material.map(r => r.user_name),materialNames) &&
    material.filter(r => r.must_be_private === true).length === 1 &&
    material.filter(r => r.must_be_private === false).length === 6,
    "Missing or substituted seven material-body obligations");
  for (const c of material) {
    const owner = modules.find(m => m.module === c.owner);
    const candidates = c.must_be_private ? privateRows : publicRows;
    const d = candidates.find(d => d.owner === c.owner && d.name === c.user_name);
    must(owner && d && c.owner_blob_sha === owner.blob_sha &&
      normalKind(c.expected_lean_kind) === "definition" &&
      normalKind(d.expected_lean_kind) === "definition" &&
      c.full_source_declaration === d.full_source_declaration &&
      c.material_definition_body === d.material_definition_body,
      "Material obligation does not bind the exact source definition");
    fullText(c.full_source_declaration,"source material declaration");
    fullText(c.material_definition_body,"source material body");
    if (!c.must_be_private) must(required.get(c.user_name)?.kind === "definition",
      "Public material body has no required public declaration");
  }
  const expectedRoots = [...owners,audit], pathOf = m => m.replaceAll(".","/") + ".lean";
  must(sourceChecks && sameSet(Object.keys(sourceChecks),expectedRoots),
    "Executed source checks must contain exactly the 16 expected roots");
  for (const m of modules) {
    must(m.path === pathOf(m.module) && /^[a-f0-9]{40}$/.test(m.blob_sha) &&
      typeof m.full_source === "string" && m.full_source.length === m.source_character_count,
      "Malformed owner source identity");
    for (const d of [...m.public_declarations,...m.private_declarations])
      must(m.full_source.includes(d.full_source_declaration), "Missing declared source text: " + d.name);
    const c = sourceChecks[m.module];
    must(c && c.blob_sha === m.blob_sha && c.sha256 === hashSource(m.full_source),
      "Executed owner bytes differ from complete inventory source: " + m.module);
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
  must(commands.length === 16, "Wrong number of actual fresh compiler commands");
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
  must(groups.PUBLIC.length === 45 && groups.CONTRACT.length === 7 &&
    groups.ORIGIN.length === 15 && groups.TOTAL.length === 1,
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
  // Resolve authored private declarations by actual owner and full user name.
  // The numeric private-name component is discovered, never fixed to zero.
  const privateUserName = a => {
    const prefix = "_private." + a.module + ".";
    if (!a.private || !a.name.startsWith(prefix)) return undefined;
    const tail = a.name.slice(prefix.length), separator = tail.indexOf(".");
    if (separator < 1 || !/^(?:0|[1-9]\d*)$/.test(tail.slice(0,separator))) return undefined;
    const user = tail.slice(separator+1);
    if (a.user_name !== undefined) must(a.user_name === user, "Private user-name tag differs");
    return user;
  };
  const namedPrivate = new Map();
  for (const spec of privateSpecs) {
    const matches = groups.AXIOMS.filter(a => a.module === spec.owner &&
      privateUserName(a) === spec.user_name);
    must(matches.length === 1, "Missing/ambiguous authored private declaration: " + spec.user_name);
    const a = matches[0];
    must(a.private && !a.required_public && a.kind === normalKind(spec.kind),
      "Private declaration has wrong actual kind/flags");
    namedPrivate.set(privateKey(spec),a);
  }
  const materialByActualName = new Map();
  for (const spec of material) {
    const a = spec.must_be_private ? namedPrivate.get(privateKey(spec)) : all.get(spec.user_name);
    must(a && a.module === spec.owner && a.kind === "definition" &&
      a.private === spec.must_be_private && a.required_public === !spec.must_be_private,
      "Material selector does not resolve to the expected actual definition");
    must(!materialByActualName.has(a.name), "Two material selectors resolve to one declaration");
    materialByActualName.set(a.name,{spec,actual:a});
  }
  const contracts = new Map();
  for (const c of groups.CONTRACT) {
    const resolved = materialByActualName.get(c.name);
    must(resolved && !contracts.has(c.name), "Unexpected/duplicate material body");
    const {spec,actual:a} = resolved;
    must(c.module === a.module && c.module === spec.owner, "Material body owner differs");
    fullText(c.body,"material definition body"); fingerprint(c.body_fingerprint);
    fingerprint(c.type_fingerprint);
    must(c.type_fingerprint === a.type_fingerprint, "Material type fingerprint differs");
    must(c.material_kind === (spec.must_be_private ? "named_private" : "public"),
      "Material selector category differs");
    must(typeof c.private === "boolean" && c.private === a.private, "Material private flag differs");
    if (spec.must_be_private) must(c.source_name === spec.user_name,
      "Private material logical source name differs");
    if (c.user_name !== undefined) must(c.user_name === spec.user_name, "Material user-name differs");
    if (c.type !== undefined) must(c.type === a.type, "Material type differs");
    if (c.kind !== undefined) must(c.kind === "definition", "Material kind differs");
    if (c.exported !== undefined) must(c.exported === a.exported, "Material export flag differs");
    if (c.required_public !== undefined) must(c.required_public === a.required_public,
      "Material required-public flag differs");
    if (c.axioms !== undefined) must(sameSet(c.axioms,a.axioms), "Material recursive axioms differ");
    const p = publics.get(c.name);
    if (!spec.must_be_private) {
      must(p && p.kind === "definition" && p.type === a.type &&
        p.type_fingerprint === a.type_fingerprint, "Public material type/origin mismatch");
    }
    contracts.set(c.name,{...c,user_name:spec.user_name,type:a.type,
      type_fingerprint:a.type_fingerprint,level_parameters:p?.level_parameters,
      axioms:a.axioms,private:a.private,exported:a.exported,required_public:a.required_public});
  }
  must(sameSet([...contracts.keys()],[...materialByActualName.keys()]),
    "Incomplete public/private material-body coverage");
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
  must(count(total.modules) === 15 && sameSet(total.allowed_axioms,allowed), "Wrong global scope/axioms");
  checkSummary(total,groups.AXIOMS,[...required.values()]);
  must(sameSet(total.distinct_axioms,[...union]), "Global/per-origin axiom unions differ");
  return {
    schema:"independent-compact-topology15-fresh-validation-v1",verdict:"PASS",
    source_commit:expectedSourceCommit,phase_lines:[start+1,end],
    plan_lines:[plans[0].start+1,plans[0].end+1],plan,strict_directory:runDir,lean_binary:leanBinary,
    invocations,counts:Object.fromEntries(Object.entries(groups).map(([k,v]) => [k,v.length])),
    total,groups,records,material_contracts:[...contracts.values()],
    named_private_declarations:[...namedPrivate.values()],
    extra_exported:groups.AXIOMS.filter(r => r.exported && !r.required_public),
    numeric_encoding:"Every JSON number is preserved as its exact decimal spelling; fingerprints are UInt64-checked strings.",
    scope:"Structural execution/source/origin/material completeness only; full type/body semantic review remains separate."
  };
}
