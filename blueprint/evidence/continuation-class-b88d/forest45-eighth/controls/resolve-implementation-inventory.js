function resolveForest45EighthInventory(inputText, deltaText, sha256) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw new Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const utf8=s=>{let n=0;for(const c of s){const p=c.codePointAt(0);n+=p<128?1:p<2048?2:p<65536?3:4;}return n;};
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sha256==="function","exact texts and UTF8 SHA256 required");
  check(sha256(inputText)==="049bcc431347be3165551d19534e0fe28ecbf79886a57ff29d083f886e0afc19","exact I7 input bytes");
  check(sha256(deltaText)==="6e0f60503d57f396f5bcb32603c6c422aa93fc27d80de98d86d82a2b34d9c1e1","exact bounded I8 delta bytes");
  const base=JSON.parse(inputText),d=JSON.parse(deltaText),out=JSON.parse(inputText);
  check(d.schema==="b88d-forest45-eighth-bounded-source-revision-v1","delta schema");
  check(d.input_inventory_resolution.effective_sha256==="049bcc431347be3165551d19534e0fe28ecbf79886a57ff29d083f886e0afc19","preceding effective inventory");
  check(base.modules.length===45&&base.required_public_declarations.length===138,"base scope");
  check(d.source_replacements.length===5&&d.changed_public_headers.length===1&&d.changed_material_declarations.length===1,"bounded change counts");
  const allowed=["CoefficientCollarClassTransport","FrozenGraphClassTransport","OriginalCoefficientReadyCutUpdate","OriginalRootCutLevelWindows","OriginalMatchedLevelClocks"].map(x=>"JainFirst.Unconditional.ContinuationLevelClass."+x);
  const byModule=new Map(d.source_replacements.map(r=>[r.module,r]));
  check(byModule.size===5&&allowed.every(m=>byModule.has(m)),"five fixed owners");
  const beforeModules=new Map(base.modules.map(m=>[m.module,m]));
  const publicUpdates=new Map(),materialUpdates=new Map();
  for(const u of d.changed_public_headers){
    check(u.name==="JainFirst.Unconditional.ContinuationLevelClass.actual_coefficientClass_eq_iff_collared_of_endClocks","only explicit-low iff header");
    const k=u.module+"::"+u.name;check(!publicUpdates.has(k)&&byModule.has(u.module),"unique affected public header");
    const old=base.required_public_declarations.find(r=>r.module===u.module&&r.name===u.name);
    check(old&&old.source_header_sha256===u.before_sha256&&sha256(old.source_header)===u.before_sha256,"old complete public header");
    check(sha256(u.source_header)===u.source_header_sha256&&u.source_header!==old.source_header,"new complete public header");
    publicUpdates.set(k,u);
  }
  for(const u of d.changed_material_declarations){
    check(u.name==="JainFirst.Unconditional.ContinuationLevelClass.frozenOutgoingGraphClass","only outgoing graph material body");
    const k=u.module+"::"+u.name;check(!materialUpdates.has(k)&&byModule.has(u.module),"unique affected material body");
    const old=base.material_public_definitions_and_structure.find(r=>r.module===u.module&&r.name===u.name);
    check(old&&old.full_source_declaration_sha256===u.before_sha256&&sha256(old.full_source_declaration)===u.before_sha256,"old full material declaration");
    check(sha256(u.full_source_declaration)===u.full_source_declaration_sha256&&u.full_source_declaration!==old.full_source_declaration,"new full material declaration");
    materialUpdates.set(k,u);
  }
  let publicRebindings=0,materialRebindings=0;
  for(const r of d.source_replacements){
    const old=beforeModules.get(r.module),m=out.modules.find(x=>x.module===r.module);
    check(old&&old.path===r.path&&old.sha===r.before_blob&&old.source_sha256===r.before_source_sha256,"old module identity");
    check(/^[a-f0-9]{40}$/.test(r.after_blob)&&/^[a-f0-9]{64}$/.test(r.source_sha256),"new source identities");
    check(Number.isSafeInteger(r.source_bytes)&&r.source_bytes>0&&Number.isSafeInteger(r.lines)&&r.lines>0,"new source metrics");
    check(r.reviews.owner&&r.reviews.machine&&r.reviews.independent,"paired source review required");
    const pl=new Map(r.public_line_bindings.map(x=>[x.name,x.line]));
    const ml=new Map(r.material_line_bindings.map(x=>[x.name,x.line]));
    const oldPublic=base.required_public_declarations.filter(x=>x.module===r.module);
    const oldMaterial=[...base.material_public_definitions_and_structure,...base.material_private_definitions].filter(x=>x.module===r.module);
    check(pl.size===r.public_line_bindings.length&&pl.size===oldPublic.length&&oldPublic.every(x=>pl.has(x.name)),"complete public line map");
    check(ml.size===r.material_line_bindings.length&&ml.size===oldMaterial.length&&oldMaterial.every(x=>ml.has(x.name||x.logical_source_name)),"complete material line map");
    check([...pl.values(),...ml.values()].every(x=>Number.isSafeInteger(x)&&x>0&&x<=r.lines),"valid source line");
    m.sha=r.after_blob;m.lines=r.lines;m.source_bytes=r.source_bytes;m.source_sha256=r.source_sha256;m.git_blob_computed=r.after_blob;m.git_blob_matches=true;
    for(const p of m.publicDeclarations){check(pl.has(p.name),"public declaration mapped");p.line=pl.get(p.name);}
    for(const p of out.required_public_declarations.filter(x=>x.module===r.module)){
      check(p.source_blob===r.before_blob,"old public source reference");
      p.source_blob=r.after_blob;p.line=pl.get(p.name);publicRebindings++;
      const u=publicUpdates.get(r.module+"::"+p.name);
      if(u){p.source_header=u.source_header;p.source_header_sha256=u.source_header_sha256;}
    }
    for(const p of [...out.material_public_definitions_and_structure,...out.material_private_definitions].filter(x=>x.module===r.module)){
      check(p.source_blob===r.before_blob,"old material source reference");
      p.source_blob=r.after_blob;p.line=ml.get(p.name||p.logical_source_name);materialRebindings++;
      const u=materialUpdates.get(r.module+"::"+(p.name||p.logical_source_name));
      if(u){p.full_source_declaration=u.full_source_declaration;p.full_source_declaration_sha256=u.full_source_declaration_sha256;}
    }
    const restored=copy(m);
    for(const key of ["sha","lines","source_bytes","source_sha256","git_blob_computed","git_blob_matches","publicDeclarations"])restored[key]=copy(old[key]);
    check(same(restored,old),"unlisted changed-owner field");
  }
  check(publicRebindings===28&&materialRebindings===13,"affected binding counts");
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(out.counts.source_bytes===d.scope.source_bytes&&out.counts.source_bytes===504342,"total implementation bytes");
  check(d.scope.implementation_origins===45&&d.scope.required_public_declarations===138&&d.scope.required_theorems===118&&d.scope.required_public_definitions===19&&d.scope.required_public_structures===1&&d.scope.printed_material_bodies===34&&d.scope.required_generated_members===20&&d.scope.expected_own_fresh_roots===46,"fixed audit scope");
  for(const m of out.modules)if(!byModule.has(m.module))check(same(m,beforeModules.get(m.module)),"other forty source owners");
  const protectedKeys=["roots","topological_order","required_public_heads","known_generated_structure_members","existing_boundary_imports","prepared_root_stage","pin_binding","material_local_instances","acceptance_gates","controls_unchanged"];
  check(same(Object.keys(d.unchanged.protected_sections_sha256),protectedKeys),"protected field list");
  for(const key of protectedKeys)check(same(out[key],base[key])&&sha256(JSON.stringify(base[key]))===d.unchanged.protected_sections_sha256[key],"protected inventory field "+key);
  check(same(out.required_public_declarations.map(x=>[x.module,x.name,x.kind]),base.required_public_declarations.map(x=>[x.module,x.name,x.kind])),"public identities and order");
  check(same(out.material_private_definitions.map(x=>[x.module,x.logical_source_name,x.kind,x.full_source_declaration]),base.material_private_definitions.map(x=>[x.module,x.logical_source_name,x.kind,x.full_source_declaration])),"all private material bodies");
  check(!Object.hasOwn(base,"eighth_failed_execution")&&!Object.hasOwn(base,"eighth_bounded_revision"),"layer not already applied");
  out.status="Eighth five-source compiler repair candidate; actual source/control binding, fresh execution and independent semantic acceptance remain required.";
  out.base_source_commit=d.base_source_commit;out.base_source_tree=d.base_source_tree;
  out.eighth_failed_execution=d.failed_execution;
  out.eighth_bounded_revision={
    schema:d.schema,input_inventory_resolution:d.input_inventory_resolution,
    bounded_delta_sha256:sha256(deltaText),expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),
    changed_public_header_names:d.changed_public_headers.map(x=>x.name),
    changed_public_material_names:d.changed_material_declarations.map(x=>x.name),
    source_bytes:d.scope.source_bytes,
    private_scope_readiness:d.private_scope_readiness,
    actual_control_binding:d.actual_control_binding,
    metadata_method:d.metadata_method,
    note:"Only the bounded implementation delta and pure resolver are published. Historical control records remain history; the current audit/launcher must be obtained from the separate actual source/control binding. The complete inventory is reconstructed locally/in memory for unchanged validators."
  };
  check(out.eighth_bounded_revision.actual_control_binding.activation_authorized_by_this_layer===false,"no activation");
  check(out.eighth_failed_execution.audit_reached===false,"no observed forest audit failure claimed");
  const reverse=copy(out);
  for(const r of d.source_replacements){
    const i=reverse.modules.findIndex(x=>x.module===r.module);reverse.modules[i]=copy(beforeModules.get(r.module));
    for(const p of reverse.required_public_declarations.filter(x=>x.module===r.module)){
      const old=base.required_public_declarations.find(x=>x.module===p.module&&x.name===p.name);
      p.source_blob=old.source_blob;p.line=old.line;p.source_header=old.source_header;p.source_header_sha256=old.source_header_sha256;
    }
    for(const field of ["material_public_definitions_and_structure","material_private_definitions"]){
      for(const p of reverse[field].filter(x=>x.module===r.module)){
        const name=p.name||p.logical_source_name,old=base[field].find(x=>x.module===p.module&&(x.name||x.logical_source_name)===name);
        p.source_blob=old.source_blob;p.line=old.line;p.full_source_declaration=old.full_source_declaration;p.full_source_declaration_sha256=old.full_source_declaration_sha256;
      }
    }
  }
  reverse.counts.source_bytes=base.counts.source_bytes;reverse.status=base.status;
  reverse.base_source_commit=base.base_source_commit;reverse.base_source_tree=base.base_source_tree;
  delete reverse.eighth_failed_execution;delete reverse.eighth_bounded_revision;
  check(JSON.stringify(reverse,null,2)+"\n"===inputText,"whole effective inventory inverse");
  const text=JSON.stringify(out,null,2)+"\n",digest=sha256(text);
  check(digest==="68030200ee4b8999ccfdb06bcfbf3f495387b8e53bff9f2b199e4d473810d4e9","exact expected output digest");
  check(utf8(text)===554655,"exact expected output bytes");
  return {inventory:out,text,sha256:digest,expanded_inventory_published:false,receipt:{
    schema:"b88d-forest45-eighth-bounded-replay-v1",
    historical_base:"9dcccb279cdf39fa85686fa994d6ef41d3067e3c",
    input_effective_sha256:"049bcc431347be3165551d19534e0fe28ecbf79886a57ff29d083f886e0afc19",
    delta_blob:"8d4bb485de413a3ac4f199bc8b7ba852491825d4",
    delta_sha256:"6e0f60503d57f396f5bcb32603c6c422aa93fc27d80de98d86d82a2b34d9c1e1",
    effective_inventory_sha256:digest,effective_inventory_utf8_bytes:utf8(text),implementation_source_bytes:504342,
    changed_source_owners:5,untouched_source_owners:40,public_source_rebindings:28,material_source_rebindings:13,
    changed_complete_public_headers:1,changed_complete_material_bodies:1,
    scope:{owners:45,public:138,material_bodies:34,generated_members:20,fresh_roots:46},
    all_protected_sections_exact:true,complete_inverse_exact:true,all_private_material_bodies_exact:true,
    historical_controls_preserved:true,actual_audit_and_launcher_binding_required_separately:true,
    graph_recomputed:false,extra_fixtures:false,compiler_acceptance_claimed:false,expanded_inventory_published:false
  }};
}
