function exercisePrimaryGeometryValidator(source,expectedRows,expectedOwners,expectedRoots,expectedMaterial) {
  const validate = eval(source + "\nvalidateFreshContinuationCompactGeometryAudit");
  const clone=x=>JSON.parse(JSON.stringify(x));
  const allowed=["Classical.choice","Quot.sound","propext"];
  const fp="18446744073709551615";
  const privateName=(e,index=0)=>"_private."+e.owner+"."+index+"."+e.name;
  function base(index=0){
    const pub=expectedRows.map(([name,module,kind])=>({name,module,kind,level_parameters:[],type_fingerprint:fp,type:"synthetic closed type for "+name}));
    const axioms=pub.map(p=>({...p,private:false,exported:true,required_public:true,axioms:p.kind==="theorem"?allowed:[]}));
    for(const e of expectedMaterial.named_private_type_obligations)
      axioms.push({name:privateName(e,index),module:e.owner,kind:e.kind,type:"synthetic private closed type for "+e.name,type_fingerprint:fp,private:true,exported:false,required_public:false,axioms:e.kind==="theorem"?allowed:[]});
    axioms.push({name:"_private."+expectedOwners[0]+".0.syntheticGenerated",module:expectedOwners[0],kind:"definition",type:"Lean.ParserDescr",type_fingerprint:fp,private:true,exported:false,required_public:false,axioms:[]});
    const contracts=expectedRows.filter(r=>r[2]==="definition").map(([name,module])=>({name,module,material_kind:"public",private:false,type_fingerprint:fp,body_fingerprint:fp,body:"synthetic complete material body for "+name}));
    for(const e of expectedMaterial.named_private_definitions)
      contracts.push({name:privateName(e,index),module:e.owner,material_kind:"named_private",source_name:e.name,private:true,type_fingerprint:fp,body_fingerprint:fp,body:"synthetic complete private body for "+e.name});
    const f={pub,axioms,contracts,origins:[],totals:[],commands:expectedRoots.map(r=>{
      const p=r.replaceAll(".","/");
      return "+ /opt/lean/bin/lean -DwarningAsError=true -j1 -M10000 -o /tmp/geometry/strict/"+p+".olean -i /tmp/geometry/strict/"+p+".ilean /work/repo/"+p+".lean";
    }),execution:{compilerStepConclusion:"success",synthetic_fixture:true},duplicateBoundary:false};
    return recount(f);
  }
  function recount(f){
    function row(module,rows,pubs){
      return {module,declarations:rows.length,private:rows.filter(r=>r.private).length,exported:rows.filter(r=>r.exported).length,required_public:pubs.length,required_theorems:pubs.filter(r=>r.kind==="theorem").length,required_definitions:pubs.filter(r=>r.kind==="definition").length,required_inductives:pubs.filter(r=>r.kind==="inductive").length,distinct_axioms:[...new Set(rows.flatMap(r=>r.axioms))].sort()};
    }
    f.origins=expectedOwners.map(o=>row(o,f.axioms.filter(r=>r.module===o),f.pub.filter(r=>r.module===o)));
    const t=row("",f.axioms,f.pub);delete t.module;
    f.totals=[{...t,modules:expectedOwners.length,allowed_axioms:allowed}];
    return f;
  }
  function json(r){
    return JSON.stringify(r).replace(/("(?:type|body)_fingerprint":)"([0-9]+)"/g,"$1$2");
  }
  function raw(f){
    const marker="CONTINUATION_LEVEL_CLASS_COMPACT_GEOMETRY_B88D_";
    const lines=["\uFEFFsynthetic preamble",marker+'PUBLIC {"name":"ignored incremental row"}',"+ lake env python3 tools/lean/lean_gate.py _strict",...f.commands];
    if(f.duplicateBoundary) lines.push("+ lake env python3 tools/lean/lean_gate.py _strict");
    for(const [kind,rows] of [["PUBLIC",f.pub],["CONTRACT",f.contracts],["AXIOMS",f.axioms],["ORIGIN",f.origins],["TOTAL",f.totals]])
      for(const r of rows) lines.push(marker+kind+" "+json(r));
    lines.push("##[group]Run cache preservation");
    return lines.join("\n")+"\n";
  }
  const results=[];
  function check(label,mutate,accept=false){
    const f=base();if(mutate)mutate(f);
    try {
      const out=validate(raw(f),expectedRows,expectedOwners,expectedRoots,f.execution,expectedMaterial);
      if(!accept) throw Error("UNEXPECTED_ACCEPT");
      if(out.records.PUBLIC[0].type_fingerprint!==fp)throw Error("UInt64 changed");
      results.push({label,result:"PASS",counts:out.counts,private_types:out.material_review.required_named_private_types});
    } catch(e){
      if(accept||String(e.message)==="UNEXPECTED_ACCEPT") throw Error(label+": "+e.message);
      results.push({label,result:"REJECT",reason:e.message});
    }
  }
  check("valid complete scope",null,true);
  const f7=base(17);
  const out7=validate(raw(f7),expectedRows,expectedOwners,expectedRoots,f7.execution,expectedMaterial);
  if(out7.material_review.required_named_private_types!==expectedMaterial.named_private_type_obligations.length)throw Error("nonzero private index lost");
  results.push({label:"valid discovered private index17",result:"PASS",counts:out7.counts,private_types:expectedMaterial.named_private_type_obligations.length});
  check("valid private helper may also be exported",f=>{f.axioms.find(r=>r.private).exported=true;recount(f);},true);
  check("missing PUBLIC",f=>{f.pub.pop();recount(f);});
  check("wrong public owner",f=>{f.pub[0].module=expectedOwners[1];recount(f);});
  check("wrong public kind",f=>{f.pub[0].kind=f.pub[0].kind==="theorem"?"definition":"theorem";recount(f);});
  check("truncated public type",f=>{f.pub[0].type="⋯";});
  check("missing public universe list",f=>{delete f.pub[0].level_parameters;});
  check("rounded fingerprint string",f=>{f.pub[0].type_fingerprint="18446744073709552000";});
  check("missing public body",f=>{f.contracts.shift();});
  check("missing second public body",f=>{f.contracts.pop();});
  check("truncated material body",f=>{f.contracts[0].body="⋯";});
  check("public body wrong material role",f=>{f.contracts.at(-1).material_kind="named_private";f.contracts.at(-1).source_name="wrong";});
  check("public body wrong actual name",f=>{f.contracts.at(-1).name+="x";});
  check("public body wrong visibility",f=>{f.contracts.at(-1).private=true;});
  check("public body wrong actual owner",f=>{f.contracts.at(-1).module=expectedOwners[0];});
  check("body type fingerprint differs",f=>{f.contracts[0].type_fingerprint="3";});
  check("missing named private row with repaired totals",f=>{f.axioms=f.axioms.filter(r=>!r.name.endsWith("."+expectedMaterial.named_private_type_obligations[0].name));recount(f);});
  check("ambiguous private logical identity with repaired totals",f=>{const r=clone(f.axioms.find(r=>r.private));r.name=r.name.replace(".0.",".19.");f.axioms.push(r);recount(f);});
  check("private type wrong kind with repaired totals",f=>{f.axioms.find(r=>r.private).kind="definition";recount(f);});
  check("private type visibility lost with repaired totals",f=>{f.axioms.find(r=>r.private).private=false;recount(f);});
  check("private type wrong owner with repaired totals",f=>{f.axioms.find(r=>r.private).module=expectedOwners[1];recount(f);});
  check("private type short logical name with repaired totals",f=>{f.axioms.find(r=>r.private).name="_private."+expectedOwners[0]+".0.compact_mixed_cast_domain_mark";recount(f);});
  check("private index not a decimal component",f=>{f.axioms.find(r=>r.private).name=f.axioms.find(r=>r.private).name.replace(".0.",".x.");recount(f);});
  check("unknown recursive axiom",f=>{f.axioms[0].axioms=["sorryAx"];recount(f);});
  check("missing actual public row with repaired totals",f=>{f.axioms.shift();recount(f);});
  check("actual public type differs",f=>{f.axioms[0].type+=" changed";});
  check("actual required flag differs",f=>{f.axioms[0].required_public=false;});
  check("actual public not exported",f=>{f.axioms[0].exported=false;recount(f);});
  check("actual origin unknown",f=>{f.axioms[0].module="Other";recount(f);});
  check("actual type truncation",f=>{f.axioms.at(-1).type="⋯";});
  check("duplicate actual name",f=>{f.axioms.push(clone(f.axioms[0]));recount(f);});
  check("bad origin count",f=>{f.origins[0].declarations++;});
  check("bad total count",f=>{f.totals[0].declarations++;});
  check("wrong allowed axioms",f=>{f.totals[0].allowed_axioms=["propext"];});
  check("wrong origin axiom union",f=>{f.origins[0].distinct_axioms=[];});
  check("duplicate origin",f=>{f.origins[1]=clone(f.origins[0]);});
  check("missing TOTAL",f=>{f.totals=[];});
  check("missing strict command",f=>{f.commands.pop();});
  check("duplicate strict boundary",f=>{f.duplicateBoundary=true;});
  check("wrong strict object path",f=>{f.commands[0]=f.commands[0].replace("/strict/","/normal/");});
  check("wrong strict interface path",f=>{f.commands[0]=f.commands[0].replace("-i /tmp/geometry/strict/","-i /tmp/other/strict/");});
  check("wrong source root",f=>{f.commands[0]=f.commands[0].replace(/\/work\/repo\/\S+\.lean$/,"/work/repo/Other.lean");});
  check("strict warning gate absent",f=>{f.commands[0]=f.commands[0].replace("-DwarningAsError=true","-DwarningAsError=false");});
  check("compiler step not successful",f=>{f.execution.compilerStepConclusion="failure";});
  return {schema:"compact-geometry-primary-validator-synthetic-fixtures/v1",synthetic_only:true,passed:results.filter(r=>r.result==="PASS").length,rejected:results.filter(r=>r.result==="REJECT").length,results};
}