function independentlyCheckParent24Fresh(raw, inventory, sourceChecks, compilerStepConclusion) {
  const require = (ok, message) => { if (!ok) throw Error(message); };
  require(compilerStepConclusion === "success", "The compiler step did not succeed");
  const decode = s => JSON.parse(s.replace(/"(?:\\[\s\S]|[^"\\])*"|-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/g,t=>t[0]==='"'?t:JSON.stringify(t)));
  const count = x => { require(typeof x==="string" && /^(?:0|[1-9]\d*)$/.test(x),"Nondecimal count");const n=Number(x);require(Number.isSafeInteger(n),"Unsafe count");return n; };
  const fingerprint = x => require(typeof x==="string" && /^(?:0|[1-9]\d*)$/.test(x) && BigInt(x)<=18446744073709551615n,"Invalid exact UInt64 fingerprint");
  const equalSet = (a,b) => a.length===b.length && new Set(a).size===a.length && new Set(b).size===b.length && a.every(x=>b.includes(x));
  const allowed=["propext","Classical.choice","Quot.sound"];
  const checkAxioms = xs => require(Array.isArray(xs) && new Set(xs).size===xs.length && xs.every(x=>allowed.includes(x)),"Unexpected recursive axiom");
  const lines=raw.replace(/^\uFEFF/,"").replace(/\x1b\[[0-9;]*m/g,"").split(/\r?\n/).map(x=>x.replace(/^\d{4}-\d\d-\d\dT\S+Z\s+/,""));
  const boundaries=lines.flatMap((x,i)=>/^\+ lake env /.test(x)&&/(?:^|\s)_strict(?:\s|$)/.test(x)?[i]:[]);
  require(boundaries.length===1,"Expected one actual strict driver");
  const start=boundaries[0]; let end=lines.findIndex((x,i)=>i>start&&x.startsWith("##[group]Run "));if(end<0)end=lines.length;
  const phase=lines.slice(start+1,end);
  require(!phase.some(x=>/^(?:error:|warning:|##\[error\])/.test(x)),"Compiler diagnostic in strict phase");
  const sourceAt=lines.findIndex(x=>x.includes('"source_commit":'));
  require(sourceAt>=0,"No logged plan");
  let planStart=sourceAt,planEnd=sourceAt;while(planStart>=0&&lines[planStart]!=="{")planStart--;while(planEnd<lines.length&&lines[planEnd]!=="}")planEnd++;
  const plan=JSON.parse(lines.slice(planStart,planEnd+1).join("\n"));
  const expectedRoots=Object.keys(sourceChecks);
  require(equalSet(plan.roots,expectedRoots),"Logged plan root inventory differs");
  require(equalSet(Object.keys(plan.source_sha256),expectedRoots),"Logged plan hash inventory differs");
  for(const m of expectedRoots)require(plan.source_sha256[m]===sourceChecks[m].sha256,"Plan source hash differs: "+m);
  const commands=phase.filter(x=>/^\+ /.test(x)&&/(?:^|\s)-DwarningAsError=true(?:\s|$)/.test(x)&&/(?:^|\s)-o\s/.test(x)&&/(?:^|\s)-i\s/.test(x));
  require(commands.length===expectedRoots.length,"Wrong actual strict compiler count");
  const paths=expectedRoots.map(m=>m.replaceAll(".","/")+".lean"),seenPaths=[],runDirs=[];
  const invocations=commands.map(line=>{
    const p=paths.find(p=>line.endsWith(" "+p)||line.endsWith("/"+p));require(p,"Unexpected compiler source");
    require(!seenPaths.includes(p),"Duplicate compiler source");seenPaths.push(p);
    const o=line.match(/(?:^|\s)-o\s+(\S+)/)?.[1],i=line.match(/(?:^|\s)-i\s+(\S+)/)?.[1];
    const os="/strict/"+p.replace(/\.lean$/,".olean"),is="/strict/"+p.replace(/\.lean$/,".ilean");
    require(o&&i&&o.endsWith(os)&&i.endsWith(is),"Output is outside the strict namespace");
    const dir=o.slice(0,-os.length);require(i===dir+is,"Object/interface namespace differs");runDirs.push(dir);
    return {source:p,source_argument:line.match(/(\S+\.lean)$/)[1],olean:o,ilean:i,command:line};
  });
  require(new Set(runDirs).size===1,"Multiple strict namespaces");
  const records=[],groups={PUBLIC:[],CONTRACT:[],AXIOMS:[],ORIGIN:[],TOTAL:[]};
  for(let i=start+1;i<end;i++){
    const m=lines[i].match(/CONTINUATION_LEVEL_CLASS_PARENT_B88D_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (\{.*\})$/);
    if(m){const value=decode(m[2]);groups[m[1]].push(value);records.push({kind:m[1],line:i+1,json:m[2],value});}
  }
  const owners=inventory.modules.map(m=>m.module),publicRows=inventory.required_public_heads;
  require(owners.length===24&&new Set(owners).size===24,"Wrong source origin inventory");
  const required=new Map(publicRows.map(r=>[r.name,{module:r.owner,kind:r.kind}]));
  require(required.size===33&&publicRows.length===33,"Wrong public source inventory");
  require(groups.PUBLIC.length===33&&groups.CONTRACT.length===0&&groups.ORIGIN.length===24&&groups.TOTAL.length===1,"Wrong audit record counts");
  require(records.at(-1)?.kind==="TOTAL","Audit did not end with TOTAL");
  const all=new Map(),perOwner=new Map(owners.map(o=>[o,[]])),actualPublic=new Map();
  for(const a of groups.AXIOMS){
    require(typeof a.name==="string"&&!all.has(a.name),"Duplicate actual-origin declaration");
    require(perOwner.has(a.module),"Unexpected actual owner");
    require(typeof a.private==="boolean"&&typeof a.exported==="boolean"&&typeof a.required_public==="boolean","Malformed origin flags");
    require(typeof a.type==="string"&&a.type.length>0&&!a.type.includes("⋯"),"Incomplete actual type");
    require(a.kind!=="axiom","New origin axiom");fingerprint(a.type_fingerprint);checkAxioms(a.axioms);
    require(a.required_public===required.has(a.name),"Required flag differs");
    all.set(a.name,a);perOwner.get(a.module).push(a);
  }
  for(const p of groups.PUBLIC){
    const expected=required.get(p.name),a=all.get(p.name);
    require(expected&&!actualPublic.has(p.name),"Unexpected/duplicate public declaration");
    require(p.module===expected.module&&p.kind===expected.kind,"Public owner/kind differs");
    require(a&&!a.private&&a.exported&&a.required_public,"Missing actual exported public row");
    require(p.type===a.type&&p.type_fingerprint===a.type_fingerprint&&p.module===a.module&&p.kind===a.kind,"Public versus origin record differs");
    require(Array.isArray(p.level_parameters),"Missing universe inventory");fingerprint(p.type_fingerprint);actualPublic.set(p.name,p);
  }
  require(actualPublic.size===required.size,"Incomplete required inventory");
  const seenOwners=new Set(),union=new Set();
  for(const o of groups.ORIGIN){
    require(perOwner.has(o.module)&&!seenOwners.has(o.module),"Unexpected/duplicate ORIGIN");seenOwners.add(o.module);
    const rows=perOwner.get(o.module),req=publicRows.filter(r=>r.owner===o.module),axes=[...new Set(rows.flatMap(r=>r.axioms))];
    require(rows.length>0&&count(o.declarations)===rows.length,"Wrong origin declaration total");
    require(count(o.private)===rows.filter(r=>r.private).length&&count(o.exported)===rows.filter(r=>r.exported).length,"Wrong origin visibility totals");
    require(count(o.required_public)===req.length&&count(o.required_theorems)===req.length&&count(o.required_definitions)===0&&count(o.required_inductives)===0,"Wrong origin required totals");
    checkAxioms(o.distinct_axioms);require(equalSet(o.distinct_axioms,axes),"Origin axiom union differs");axes.forEach(a=>union.add(a));
  }
  const t=groups.TOTAL[0];
  require(count(t.modules)===24&&count(t.declarations)===all.size,"Wrong global origin totals");
  require(count(t.private)===groups.AXIOMS.filter(r=>r.private).length&&count(t.exported)===groups.AXIOMS.filter(r=>r.exported).length,"Wrong global visibility totals");
  require(count(t.required_public)===33&&count(t.required_theorems)===33&&count(t.required_definitions)===0&&count(t.required_inductives)===0,"Wrong global public totals");
  require(equalSet(t.allowed_axioms,allowed)&&equalSet(t.distinct_axioms,[...union]),"Wrong global axiom union");
  return {schema:"independent-parent24-fresh-validation-v1",verdict:"PASS",phase_lines:[start+1,end],plan_lines:[planStart+1,planEnd+1],plan,strict_directory:runDirs[0],invocations,counts:Object.fromEntries(Object.entries(groups).map(([k,v])=>[k,v.length])),total:t,groups,records,extra_exported:groups.AXIOMS.filter(r=>r.exported&&!r.required_public)};
}
