function independentForestValidatorFixtures(validate, oldValidate, expectedRows, expectedOwners, expectedRoots, expectedMaterial) {
  const clone = x => JSON.parse(JSON.stringify(x));
  const allowed = ["Classical.choice","Quot.sound","propext"];
  let serial = 0;
  const fp = () => (9007199254740993n + BigInt(serial++)).toString();
  const record = (name,module,kind,priv,exported,required) => ({
    name,module,kind,private:priv,exported,required_public:required,
    type:"Synthetic complete type for "+name,type_fingerprint:fp(),
    axioms:kind==="theorem"?allowed.slice():[]
  });
  const g={PUBLIC:[],CONTRACT:[],AXIOMS:[],ORIGIN:[],TOTAL:[]};
  for(const [name,module,kind] of expectedRows){
    const a=record(name,module,kind,false,true,true);
    g.AXIOMS.push(a);
    g.PUBLIC.push({name,module,kind,type:a.type,type_fingerprint:a.type_fingerprint,level_parameters:[]});
    if(kind==="definition")g.CONTRACT.push({
      name,module,material_kind:"public",private:false,type_fingerprint:a.type_fingerprint,
      body:"Synthetic complete value for "+name,body_fingerprint:fp()
    });
  }
  for(const e of expectedMaterial.named_private_definitions){
    const name="_private.IndependentFixture.0."+e.name,a=record(name,e.owner,"definition",true,false,false);
    g.AXIOMS.push(a);g.CONTRACT.push({
      name,module:e.owner,source_name:e.name,material_kind:"named_private",private:true,
      type_fingerprint:a.type_fingerprint,body:"Synthetic private value "+e.name,body_fingerprint:fp()
    });
  }
  for(const [i,e] of expectedMaterial.anonymous_instances.entries()){
    const priv=e.must_be_private,name=(priv?"_private.IndependentFixture.":"IndependentFixture.")+"inst"+i;
    const a=record(name,e.owner,"definition",priv,!priv,false);
    g.AXIOMS.push(a);g.CONTRACT.push({
      name,module:e.owner,instance_class:e.class_name,material_kind:"instance",private:priv,
      type_fingerprint:a.type_fingerprint,body:"Synthetic instance value "+e.class_name,body_fingerprint:fp()
    });
  }
  for(const e of expectedMaterial.generated_state_members)
    g.AXIOMS.push(record(e.name,e.owner,e.kind,false,true,false));
  function summarize(rows,pubs){
    return {declarations:rows.length,private:rows.filter(r=>r.private).length,
      exported:rows.filter(r=>r.exported).length,required_public:pubs.length,
      required_theorems:pubs.filter(r=>r.kind==="theorem").length,
      required_definitions:pubs.filter(r=>r.kind==="definition").length,
      required_inductives:pubs.filter(r=>r.kind==="inductive").length,
      distinct_axioms:[...new Set(rows.flatMap(r=>r.axioms))]};
  }
  function summaries(data){
    data.ORIGIN=expectedOwners.map(module=>({module,...summarize(data.AXIOMS.filter(r=>r.module===module),data.PUBLIC.filter(r=>r.module===module))}));
    data.TOTAL=[{modules:expectedOwners.length,...summarize(data.AXIOMS,data.PUBLIC),allowed_axioms:allowed.slice()}];
  }
  summaries(g);
  const strict="+ lake env python tools/lean/local_ci.py _strict --fixture";
  const commands=expectedRoots.map(n=>{
    const p=n.replaceAll(".","/");
    return "+ lake env lean -DwarningAsError=true -o /tmp/independent-fixture/strict/"+p+".olean -i /tmp/independent-fixture/strict/"+p+".ilean "+p+".lean";
  });
  const serialize = r => JSON.stringify(r).replace(/"(type_fingerprint|body_fingerprint)":"(\d+)"/g,'"$1":$2');
  function raw(data,cmds=commands,driver=strict){
    return [driver,...cmds,...Object.entries(data).flatMap(([kind,rs])=>rs.map(r=>"CONTINUATION_LEVEL_CLASS_FOREST_B88D_"+kind+" "+serialize(r)))].join("\n")+"\n";
  }
  const execution={compilerStepConclusion:"success",scope:"synthetic parser fixture, not Lean evidence"};
  const call = (data=g,cmds=commands,driver=strict,exec=execution,mat=expectedMaterial) =>
    validate(raw(data,cmds,driver),expectedRows,expectedOwners,expectedRoots,exec,mat);
  const ok=call();
  const baseline=clone(g);baseline.CONTRACT=baseline.CONTRACT.filter(r=>r.material_kind==="public");
  const oldOk=oldValidate(raw(baseline),expectedRows,expectedOwners,expectedRoots,execution);
  const tests=[];
  function fails(name,mutate){
    const x={data:clone(g),commands:commands.slice(),driver:strict,execution:clone(execution),material:clone(expectedMaterial)};
    mutate(x);
    try{call(x.data,x.commands,x.driver,x.execution,x.material);tests.push({name,passed:false,error:"unexpected acceptance"});}
    catch(e){tests.push({name,passed:true,error:String(e.message)});}
  }
  fails("required material inventory absent",x=>{x.material=undefined; /* bypass default parameter */ x.material=null;});
  fails("private body omitted",x=>{x.data.CONTRACT.splice(x.data.CONTRACT.findIndex(r=>r.material_kind==="named_private"),1);});
  fails("anonymous instance body omitted",x=>{x.data.CONTRACT.splice(x.data.CONTRACT.findIndex(r=>r.material_kind==="instance"),1);});
  fails("wrong private logical source identity",x=>{x.data.CONTRACT.find(r=>r.material_kind==="named_private").source_name+=".wrong";});
  fails("duplicated private logical source identity",x=>{const ps=x.data.CONTRACT.filter(r=>r.material_kind==="named_private");ps[1].source_name=ps[0].source_name;});
  fails("wrong instance class",x=>{x.data.CONTRACT.find(r=>r.material_kind==="instance").instance_class="WrongClass";});
  fails("required-private instance changed to nonprivate",x=>{x.data.CONTRACT.find(r=>r.material_kind==="instance"&&r.private).private=false;});
  fails("material body actual-origin visibility mismatch",x=>{const r=x.data.CONTRACT.find(r=>r.material_kind==="named_private");x.data.AXIOMS.find(a=>a.name===r.name).private=false;});
  fails("material body actual-origin owner mismatch",x=>{const r=x.data.CONTRACT.find(r=>r.material_kind==="named_private");x.data.AXIOMS.find(a=>a.name===r.name).module=expectedOwners.find(m=>m!==r.module);});
  fails("material body actual-origin kind mismatch",x=>{const r=x.data.CONTRACT.find(r=>r.material_kind==="named_private");x.data.AXIOMS.find(a=>a.name===r.name).kind="theorem";});
  fails("material type fingerprint mismatch",x=>{x.data.CONTRACT.find(r=>r.material_kind==="named_private").type_fingerprint="9007199254740992";});
  fails("public definition type fingerprint mismatch",x=>{x.data.CONTRACT.find(r=>r.material_kind==="public").type_fingerprint="9007199254740992";});
  fails("UInt64 overflow",x=>{x.data.CONTRACT[0].body_fingerprint="18446744073709551616";});
  fails("private body truncated",x=>{x.data.CONTRACT.find(r=>r.material_kind==="named_private").body="value ⋯";});
  fails("actual-origin type truncated",x=>{x.data.AXIOMS[0].type="type ⋯";});
  fails("generated projection omitted with summaries repaired",x=>{const n=expectedMaterial.generated_state_members[0].name;x.data.AXIOMS=x.data.AXIOMS.filter(r=>r.name!==n);summaries(x.data);});
  fails("generated constructor omitted with summaries repaired",x=>{const n=expectedMaterial.state_constructor;x.data.AXIOMS=x.data.AXIOMS.filter(r=>r.name!==n);summaries(x.data);});
  fails("generated projection wrong kind",x=>{x.data.AXIOMS.find(r=>r.name===expectedMaterial.generated_state_members[0].name).kind="definition";});
  fails("generated projection made private",x=>{x.data.AXIOMS.find(r=>r.name===expectedMaterial.generated_state_members[0].name).private=true;});
  fails("forbidden recursive axiom",x=>{x.data.AXIOMS[0].axioms.push("sorryAx");});
  fails("incorrect actual-origin axiom union",x=>{x.data.ORIGIN[0].distinct_axioms=[];});
  fails("repeated fresh driver",x=>{x.driver+="\n"+strict;});
  fails("missing strict compiler command",x=>{x.commands.pop();});
  fails("wrong strict object namespace",x=>{x.commands[0]=x.commands[0].replace("-o /tmp/independent-fixture/strict/","-o /tmp/independent-fixture/cached/");});
  fails("different object and interface run paths",x=>{x.commands[0]=x.commands[0].replace("-i /tmp/independent-fixture/","-i /tmp/wrong-run/");});
  fails("compiler-step success absent",x=>{x.execution.compilerStepConclusion="failure";});
  const max=clone(g);max.PUBLIC[0].type_fingerprint="18446744073709551615";max.AXIOMS.find(r=>r.name===max.PUBLIC[0].name).type_fingerprint=max.PUBLIC[0].type_fingerprint;
  if(max.PUBLIC[0].kind==="definition")max.CONTRACT.find(r=>r.name===max.PUBLIC[0].name).type_fingerprint=max.PUBLIC[0].type_fingerprint;
  const maxOk=call(max);
  return {scope:"Independent synthetic validator tests only; no Lean elaboration or theorem acceptance",
    fixture_counts:ok.counts,material_counts:ok.material_review,
    old_baseline_accepts_same_nonmaterial_records:oldOk.counts,
    exact_first_fingerprint:ok.records.PUBLIC[0].type_fingerprint,
    exact_max_UInt64:maxOk.records.PUBLIC[0].type_fingerprint,
    rejection_tests:tests,all_rejections_pass:tests.every(x=>x.passed)};
}
