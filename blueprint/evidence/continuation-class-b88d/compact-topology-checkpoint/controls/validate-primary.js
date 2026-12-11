function losslessJsonNumbers(raw){
  let out="";
  for(let i=0;i<raw.length;){
    const c=raw[i];
    if(c==='"'){
      const start=i++;
      let closed=false;
      while(i<raw.length){if(raw[i]==="\\"){i+=2;continue;}if(raw[i++]==='"'){closed=true;break;}}
      if(!closed)throw Error("Unterminated JSON string");
      out+=raw.slice(start,i);
    }else if(c==="-"||/[0-9]/.test(c)){
      const m=raw.slice(i).match(/^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/);
      if(!m)throw Error("Invalid JSON number");
      out+=JSON.stringify(m[0]);i+=m[0].length;
    }else{out+=c;i++;}
  }
  return JSON.parse(out);
}

function validateFreshContinuationCompactTopologyAudit(raw, expectedRows, expectedOwners, expectedRoots, execution, expectedMaterial) {
  function require(p, message) { if (!p) throw new Error(message); }
  require(execution && execution.compilerStepConclusion === "success", "Compiler step has not succeeded");
  const clean = raw.replace(/\x1b\[[0-9;]*m/g, "");
  const lines = clean.split(/\r?\n/).map(x => x.replace(/^\d{4}-\d\d-\d\dT\S+Z\s+/, ""));
  const boundaries = [];
  for (let i=0;i<lines.length;i++) if (/^\+ lake env /.test(lines[i]) && /(?:^|\s)_strict(?:\s|$)/.test(lines[i])) boundaries.push(i);
  require(boundaries.length === 1, "Expected exactly one actual fresh driver invocation");
  const start = boundaries[0];
  let end = lines.length;
  for(let i=start+1;i<lines.length;i++) if (lines[i].startsWith("##[group]Run ")) { end=i; break; }
  const phase = lines.slice(start+1,end);
  const compilerLines = phase.filter(x => /^\+ /.test(x) && /(?:^|\s)-DwarningAsError=true(?:\s|$)/.test(x) && /(?:^|\s)-o\s/.test(x) && /(?:^|\s)-i\s/.test(x));
  require(compilerLines.length === expectedRoots.length, "Unexpected number of actual fresh compiler invocations: "+compilerLines.length);
  const rootPaths = expectedRoots.map(x=>x.replaceAll(".","/")+".lean");
  const seenPaths = new Set(), freshDirectories = new Set();
  const commands = compilerLines.map(line=>{
    const source = rootPaths.find(p=>line.endsWith(" "+p) || line.endsWith("/"+p));
    require(source, "Fresh compiler command does not end with an expected root: "+line);
    require(!seenPaths.has(source), "Root compiled more than once in fresh phase: "+source); seenPaths.add(source);
    const om = line.match(/(?:^|\s)-o\s+(\S+)/), im = line.match(/(?:^|\s)-i\s+(\S+)/);
    require(om && im, "Missing explicit fresh output paths");
    const obase=source.replace(/\.lean$/, ".olean"), ibase=source.replace(/\.lean$/, ".ilean");
    require(om[1].endsWith("/strict/"+obase), "Output is not in the strict namespace: "+om[1]);
    require(im[1].endsWith("/strict/"+ibase), "Interface is not in the strict namespace: "+im[1]);
    const dir=om[1].slice(0,-("/strict/"+obase).length);
    require(im[1]===dir+"/strict/"+ibase, "Fresh object/interface run paths disagree");
    freshDirectories.add(dir);
    return {source,source_argument:line.match(/\s(\S+\.lean)$/)[1],olean:om[1],ilean:im[1],command:line};
  });
  require(freshDirectories.size===1,"More than one fresh run directory");
  const groups={PUBLIC:[],CONTRACT:[],AXIOMS:[],ORIGIN:[],TOTAL:[]}, rawRecords=[];
  for(const line of phase) {
    const m=line.match(/CONTINUATION_LEVEL_CLASS_COMPACT_TOPOLOGY_B88D_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (\{.*\})$/);
    if(!m) continue;
    const value=losslessJsonNumbers(m[2]); groups[m[1]].push(value); rawRecords.push({kind:m[1],json:m[2]});
  }
  const count=x=>{require(typeof x==="string" && /^(?:0|[1-9]\d*)$/.test(x),"Count is not a decimal string");const n=Number(x);require(Number.isSafeInteger(n),"Count exceeds safe integer");return n;};
  const fingerprint=x=>require(typeof x==="string" && /^(?:0|[1-9]\d*)$/.test(x) && BigInt(x)<=18446744073709551615n,"Invalid or rounded UInt64 fingerprint");
  const allowed=["Classical.choice","Quot.sound","propext"];
  const sorted=x=>[...x].sort();
  const sameSet=(x,y)=>JSON.stringify(sorted(x))===JSON.stringify(sorted(y));
  const requireAxioms=(xs,label)=>{require(Array.isArray(xs),"Missing axioms: "+label);require(new Set(xs).size===xs.length,"Duplicate axiom: "+label);require(xs.every(x=>allowed.includes(x)),"Disallowed axiom: "+label);};
  const expectedMap=new Map(expectedRows.map(([name,module,kind])=>[name,{module,kind}]));
  require(expectedMap.size===expectedRows.length,"Duplicate expected public declaration");
  require(new Set(expectedOwners).size===expectedOwners.length,"Duplicate expected origin");
  require(groups.PUBLIC.length===expectedRows.length,"Wrong PUBLIC count");
  const expectedDefinitions=expectedRows.filter(row=>row[2]==="definition");
  require(expectedMaterial && Array.isArray(expectedMaterial.named_private_definitions) &&
    Array.isArray(expectedMaterial.anonymous_instances) &&
    Array.isArray(expectedMaterial.generated_state_members) &&
    Array.isArray(expectedMaterial.public_definition_names),"Missing independently bound material inventory");
  require(sameSet(expectedMaterial.public_definition_names,expectedDefinitions.map(row=>row[0])),
    "Material/public definition inventories differ");
  const expectedPrivate=new Map(expectedMaterial.named_private_definitions.map(row=>[row.name,row]));
  require(Array.isArray(expectedMaterial.named_private_type_obligations),
    "Missing mandatory named-private type inventory");
  const expectedPrivateTypes=new Map(expectedMaterial.named_private_type_obligations.map(row=>[row.name,row]));
  require(expectedPrivateTypes.size===expectedMaterial.named_private_type_obligations.length,
    "Duplicate required named-private source identity");
  function isPrivateSource(row,expected){
    const prefix="_private."+expected.owner+".";
    if(typeof row.name!=="string" || !row.name.startsWith(prefix)) return false;
    const suffix=row.name.slice(prefix.length), split=suffix.indexOf(".");
    return split>0 && /^(?:0|[1-9]\d*)$/.test(suffix.slice(0,split)) &&
      suffix.slice(split+1)===expected.name;
  }
  for(const expected of expectedPrivateTypes.values()){
    require(expectedOwners.includes(expected.owner),
      "Required named-private type has an unexpected owner");
    require(expected.kind==="theorem" || expected.kind==="definition",
      "Required named-private type has an unexpected kind");
    require(!expectedMap.has(expected.name),
      "Required private source is also an explicit public head");
  }
  for(const expected of expectedPrivate.values()){
    const typed=expectedPrivateTypes.get(expected.name);
    require(typed && typed.owner===expected.owner && typed.kind==="definition",
      "Private material body is absent from mandatory private type inventory");
  }
  const instanceKey=(owner,head)=>owner+"|"+head;
  const expectedInstances=new Map(expectedMaterial.anonymous_instances.map(row=>[instanceKey(row.owner,row.class_name),row]));
  const expectedGenerated=new Map(expectedMaterial.generated_state_members.map(row=>[row.name,row]));
  require(expectedPrivate.size===expectedMaterial.named_private_definitions.length,
    "Duplicate material private source identity");
  require(expectedInstances.size===expectedMaterial.anonymous_instances.length,
    "Duplicate material anonymous instance selector");
  require(expectedGenerated.size===expectedMaterial.generated_state_members.length,
    "Duplicate required generated state member");
  for(const row of [...expectedPrivate.values(),...expectedInstances.values(),...expectedGenerated.values()])
    require(expectedOwners.includes(row.owner),"Material inventory has an unexpected origin");
  for(const name of expectedGenerated.keys()) require(!expectedMap.has(name),
    "Generated state member is already counted as an explicit public head");
  const expectedBodyCount=expectedDefinitions.length+expectedPrivate.size+expectedInstances.size;
  require(expectedMaterial.expected_contract_bodies===expectedBodyCount,
    "Material body inventory count is inconsistent");
  require(groups.CONTRACT.length===expectedBodyCount,"Wrong CONTRACT count");
  require(groups.ORIGIN.length===expectedOwners.length,"Wrong ORIGIN count");
  require(groups.TOTAL.length===1,"Wrong TOTAL count");
  require(groups.AXIOMS.length>=expectedRows.length,"Too few actual-origin declarations");
  const publicMap=new Map(), axiomMap=new Map(), originMap=new Map();
  for(const r of groups.PUBLIC){
    require(!publicMap.has(r.name),"Duplicate PUBLIC name");const e=expectedMap.get(r.name);require(e&&e.module===r.module&&e.kind===r.kind,"Unexpected PUBLIC contract owner/kind: "+r.name);
    require(typeof r.type==="string"&&r.type.length>0&&!r.type.includes("⋯"),"Missing/truncated PUBLIC type");
    require(Array.isArray(r.level_parameters)&&r.level_parameters.every(x=>typeof x==="string"),"Missing universe parameter list");
    fingerprint(r.type_fingerprint); publicMap.set(r.name,r);
  }
  const contractMap=new Map(),seenPrivate=new Set(),seenInstances=new Set();
  for(const r of groups.CONTRACT){
    require(typeof r.name==="string"&&!contractMap.has(r.name),"Missing or duplicate CONTRACT name");
    require(typeof r.private==="boolean","Material body is missing its visibility flag");
    require(typeof r.body==="string"&&r.body.length>0&&!r.body.includes("⋯"),
      "Missing/truncated definition body: "+r.name);
    fingerprint(r.body_fingerprint);fingerprint(r.type_fingerprint);
    if(r.material_kind==="public"){
      const p=publicMap.get(r.name);
      require(p && p.kind==="definition" && p.module===r.module && !r.private,
        "Contract body is not the expected public definition: "+r.name);
      require(p.type_fingerprint===r.type_fingerprint,
        "Public contract type fingerprint differs: "+r.name);
    }else if(r.material_kind==="named_private"){
      const e=expectedPrivate.get(r.source_name);
      require(e && e.owner===r.module && r.private && !publicMap.has(r.name) && isPrivateSource(r,e),
        "Contract body is not the expected material private definition: "+r.name);
      require(!seenPrivate.has(r.source_name),"Duplicate logical private body identity");
      seenPrivate.add(r.source_name);
    }else if(r.material_kind==="instance"){
      const key=instanceKey(r.module,r.instance_class),e=expectedInstances.get(key);
      require(e && (!e.must_be_private || r.private) && !publicMap.has(r.name),
        "Contract body is not the expected anonymous instance: "+r.name);
      require(!seenInstances.has(key),"Duplicate anonymous instance body selector");
      seenInstances.add(key);
    }else require(false,"Unknown material body role: "+r.name);
    contractMap.set(r.name,r);
  }
  for(const [name] of expectedDefinitions) require(contractMap.has(name),
    "Public definition body omitted: "+name);
  for(const name of expectedPrivate.keys()) require(seenPrivate.has(name),
    "Material private definition body omitted: "+name);
  for(const key of expectedInstances.keys()) require(seenInstances.has(key),
    "Material anonymous instance body omitted: "+key);
  for(const r of groups.AXIOMS){
    require(typeof r.name==="string"&&!axiomMap.has(r.name),"Missing or duplicate AXIOMS name");
    require(expectedOwners.includes(r.module),"Unexpected actual owner: "+r.module);
    require(typeof r.type==="string"&&r.type.length>0&&!r.type.includes("⋯"),"Missing/truncated actual-origin type");
    require(typeof r.kind==="string"&&r.kind.length>0,"Missing actual declaration kind");
    require(typeof r.private==="boolean"&&typeof r.exported==="boolean"&&typeof r.required_public==="boolean","Non-boolean declaration flags");
    fingerprint(r.type_fingerprint);requireAxioms(r.axioms,r.name);
    require(r.required_public===expectedMap.has(r.name),"Required-public flag mismatch: "+r.name);
    if(r.required_public){
      const p=publicMap.get(r.name);require(p && !r.private && r.exported,"Required public head is not exported/nonprivate");
      require(p.module===r.module&&p.kind===r.kind&&p.type===r.type&&p.type_fingerprint===r.type_fingerprint,"Public/actual-origin type or identity mismatch: "+r.name);
    }
    axiomMap.set(r.name,r);
  }
  for(const [name] of expectedMap) require(axiomMap.has(name),"Public head omitted from actual-origin enumeration: "+name);
  const resolvedPrivateTypes=[];
  for(const expected of expectedPrivateTypes.values()){
    const matches=groups.AXIOMS.filter(row=>row.module===expected.owner && isPrivateSource(row,expected));
    require(matches.length===1,"Required named-private type is absent or ambiguous: "+expected.name);
    const row=matches[0];
    require(row.private && !row.required_public && row.kind===expected.kind,
      "Required named-private type has changed flags/kind: "+expected.name);
    resolvedPrivateTypes.push({source_name:expected.name,actual_name:row.name,module:row.module,
      kind:row.kind,type_fingerprint:row.type_fingerprint});
  }
  for(const [name,r] of contractMap){
    const a=axiomMap.get(name);
    require(a && a.module===r.module && a.kind==="definition" &&
      a.private===r.private && a.type_fingerprint===r.type_fingerprint,
      "Material body/actual-origin type or identity mismatch: "+name);
  }
  for(const [name,e] of expectedGenerated){
    const a=axiomMap.get(name);
    require(a && a.module===e.owner && a.kind===e.kind && a.exported &&
      !a.private && !a.required_public,
      "Required generated state member missing or changed: "+name);
  }
  function checkSummary(r,rows,pubs,label){
    require(count(r.declarations)===rows.length,"Declaration total mismatch: "+label);
    require(count(r.private)===rows.filter(x=>x.private).length,"Private total mismatch: "+label);
    require(count(r.exported)===rows.filter(x=>x.exported).length,"Exported total mismatch: "+label);
    require(count(r.required_public)===pubs.length,"Required total mismatch: "+label);
    for(const [key,kind] of [["required_theorems","theorem"],["required_definitions","definition"],["required_inductives","inductive"]])
      require(count(r[key])===pubs.filter(x=>x.kind===kind).length,"Required kind total mismatch: "+label);
    requireAxioms(r.distinct_axioms,label);const actual=[...new Set(rows.flatMap(x=>x.axioms))];
    require(sameSet(actual,r.distinct_axioms),"Axiom union mismatch: "+label);
  }
  for(const r of groups.ORIGIN){
    require(expectedOwners.includes(r.module)&&!originMap.has(r.module),"Unexpected/duplicate origin");
    const rows=groups.AXIOMS.filter(x=>x.module===r.module), pubs=groups.PUBLIC.filter(x=>x.module===r.module);
    require(rows.length>0&&pubs.length>0,"Empty actual origin/public contract inventory");
    checkSummary(r,rows,pubs,r.module);originMap.set(r.module,r);
  }
  const total=groups.TOTAL[0];require(count(total.modules)===expectedOwners.length,"Module total mismatch");
  checkSummary(total,groups.AXIOMS,groups.PUBLIC,"TOTAL");
  require(sameSet(total.allowed_axioms,allowed),"Allowed axiom policy mismatch");
  return {schema:"continuation-class-compact-topology-b88d-fresh-audit-records-v1",execution,
    fresh_driver_command:lines[start],fresh_phase_line_range_one_based:[start+1,end],
    fresh_directory:[...freshDirectories][0],compiler_commands:commands,
    counts:{public:groups.PUBLIC.length,contracts:groups.CONTRACT.length,actual_origin_declarations:groups.AXIOMS.length,origins:groups.ORIGIN.length,totals:groups.TOTAL.length},
    material_review:{public_definition_bodies:expectedDefinitions.length,
      named_private_definition_bodies:seenPrivate.size,anonymous_instance_bodies:seenInstances.size,
      required_generated_state_members:expectedGenerated.size,
      required_named_private_types:resolvedPrivateTypes.length,
      resolved_named_private_types:resolvedPrivateTypes,
      inventory:expectedMaterial},
    exact_number_encoding:"All JSON numbers were lexically converted to decimal strings before parsing; UInt64 type/body fingerprints have not passed through JavaScript Number.",
    records:groups,raw_json_records:rawRecords,
    limitations:["The record parser checks complete raw fresh-phase output and cross-record consistency. It does not independently execute Lean or rehash borrowed cache archive bytes.","Driver-enforced source/import/configuration stability must be bound separately to the reviewed driver and successful compiler step."]};
}
