function resolveForest45TenthInventory(inputText, deltaText, sha256) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw new Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const utf8=s=>{let n=0;for(const c of s){const p=c.codePointAt(0);n+=p<128?1:p<2048?2:p<65536?3:4;}return n;};
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sha256==="function","exact texts and UTF8 SHA256 required");
  check(sha256(inputText)==="d76dfb7a175f6028af3466b50617cda18aadb43da70bb22470c20b2341057faa","exact I9 input bytes");
  check(sha256(deltaText)==="3331ad59acaae4196f35d22d3ae8af7590ed5b15168b32692d84a712890abe7f","exact tenth bounded delta bytes");
  const base=JSON.parse(inputText),d=JSON.parse(deltaText),out=JSON.parse(inputText);
  check(d.schema==="b88d-forest45-tenth-bounded-source-revision-v1","schema");
  check(d.input_inventory_resolution.effective_sha256===sha256(inputText),"input linkage");
  check(base.modules.length===45&&base.required_public_declarations.length===138,"base scope");
  check(d.source_replacements.length===2,"two sources only");
  const allowed=["ActualCollaredForestClassTransfer","OriginalCompleteLevelReadback"].map(x=>"JainFirst.Unconditional.ContinuationLevelClass."+x);
  const replacements=new Map(d.source_replacements.map(r=>[r.module,r]));
  check(replacements.size===2&&allowed.every(m=>replacements.has(m)),"two fixed source owners");
  const beforeModules=new Map(base.modules.map(m=>[m.module,m]));
  let publicRebindings=0,publicPositionChanges=0,nestedPositionChanges=0;
  for(const r of d.source_replacements){
    const old=beforeModules.get(r.module),m=out.modules.find(x=>x.module===r.module);
    check(old&&old.path===r.path&&old.sha===r.before_blob&&old.source_sha256===r.before_source_sha256,"old source identity");
    check(/^[a-f0-9]{40}$/.test(r.after_blob)&&/^[a-f0-9]{64}$/.test(r.source_sha256),"new source hashes");
    check(Number.isSafeInteger(r.source_bytes)&&r.source_bytes>0&&r.before_lines===old.lines&&r.lines===old.lines+5,"source metrics and exact five-line increase");
    check(r.reviews.owner&&r.reviews.independent,"paired source reviews");
    const expectedPublic=base.required_public_declarations.filter(p=>p.module===r.module);
    const pb=new Map(r.public_bindings.map(p=>[p.name,p]));
    check(pb.size===r.public_bindings.length&&pb.size===expectedPublic.length,"complete public map");
    for(const p of expectedPublic){
      const b=pb.get(p.name);
      check(b&&b.before_line===p.line&&b.source_header_sha256===p.source_header_sha256&&sha256(p.source_header)===b.source_header_sha256,"unchanged complete public header");
      const samePosition=p.name.endsWith(".filled_level_values_off_after_refinement");
      check(b.line===p.line+(samePosition?0:5),"exact public position rebind");
    }
    check(r.material_bindings.length===0,"no changed-owner material bindings");
    for(const field of ["material_public_definitions_and_structure","material_private_definitions"])
      check(base[field].filter(p=>p.module===r.module).length===0,"changed owners have no material declarations");
    m.sha=r.after_blob;m.source_sha256=r.source_sha256;m.source_bytes=r.source_bytes;m.lines=r.lines;m.git_blob_computed=r.after_blob;m.git_blob_matches=true;
    check(m.publicDeclarations.length===pb.size,"nested public declaration coverage");
    for(const p of m.publicDeclarations){
      const b=pb.get(p.name);
      check(b&&p.line===b.before_line,"nested old public position");
      if(p.line!==b.line)nestedPositionChanges++;
      p.line=b.line;
    }
    const restored=copy(m);
    for(const key of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches","publicDeclarations"])restored[key]=copy(old[key]);
    check(same(restored,old),"unlisted changed-module field");
    const restoreNested=copy(m.publicDeclarations);
    for(const p of restoreNested)p.line=old.publicDeclarations.find(x=>x.name===p.name).line;
    check(same(restoreNested,old.publicDeclarations),"nested public field other than line changed");
    for(const p of out.required_public_declarations.filter(p=>p.module===r.module)){
      const before=base.required_public_declarations.find(x=>x.module===r.module&&x.name===p.name),b=pb.get(p.name);
      check(p.source_blob===r.before_blob&&p.line===b.before_line,"old public source reference/line");
      if(p.line!==b.line)publicPositionChanges++;
      p.source_blob=r.after_blob;p.line=b.line;publicRebindings++;
      const restoredPublic=copy(p);restoredPublic.source_blob=before.source_blob;restoredPublic.line=before.line;
      check(same(restoredPublic,before),"public field other than source identity/line changed");
    }
  }
  check(publicRebindings===8&&publicPositionChanges===7&&nestedPositionChanges===7,"exact eight public rebindings/seven positions");
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(out.counts.source_bytes===505396&&d.scope.source_bytes===505396,"source total");
  const restoredCounts=copy(out.counts);restoredCounts.source_bytes=base.counts.source_bytes;
  check(same(restoredCounts,base.counts),"count other than source bytes changed");
  check(d.scope.implementation_origins===45&&d.scope.required_public_declarations===138&&d.scope.required_theorems===118&&d.scope.required_public_definitions===19&&d.scope.required_public_structures===1&&d.scope.printed_material_bodies===34&&d.scope.required_generated_members===20&&d.scope.expected_own_fresh_roots===46,"scope unchanged");
  for(const m of out.modules)if(!replacements.has(m.module))check(same(m,beforeModules.get(m.module)),"other43 owners");
  const protectedKeys=["roots","topological_order","required_public_heads","known_generated_structure_members","existing_boundary_imports","prepared_root_stage","pin_binding","material_local_instances","acceptance_gates","controls_unchanged","eighth_failed_execution","eighth_bounded_revision","ninth_failed_execution","ninth_bounded_revision"];
  check(same(Object.keys(d.unchanged.protected_sections_sha256),protectedKeys),"protected field list");
  for(const key of protectedKeys)check(same(out[key],base[key])&&sha256(JSON.stringify(base[key]))===d.unchanged.protected_sections_sha256[key],"protected field "+key);
  check(same(out.required_public_declarations.map(p=>[p.module,p.name,p.kind,p.source_header,p.source_header_sha256]),base.required_public_declarations.map(p=>[p.module,p.name,p.kind,p.source_header,p.source_header_sha256])),"all138 complete public headers/kinds/order");
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])
    check(same(out[field],base[field]),"all material source records/bodies/positions exact");
  check(!Object.hasOwn(base,"tenth_failed_execution")&&!Object.hasOwn(base,"tenth_bounded_revision"),"layer already applied");
  out.status="Tenth two-source binder/readback repair candidate; actual source/control binding, fresh execution and independent semantic acceptance remain required.";
  out.base_source_commit=d.base_source_commit;out.base_source_tree=d.base_source_tree;
  out.tenth_failed_execution=d.failed_execution;
  out.tenth_bounded_revision={
    schema:d.schema,input_inventory_resolution:d.input_inventory_resolution,bounded_delta_sha256:sha256(deltaText),expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),
    source_bytes:505396,unchanged_complete_public_headers:true,unchanged_full_material_declarations:true,
    source_metadata_rebindings:{public:8,material:0,changed_public_positions:7},
    line_rebinding:d.line_rebinding,actual_control_binding:d.actual_control_binding,metadata_method:d.metadata_method,
    note:"Only the bounded implementation delta and pure resolver are published. All prior control/source records remain history. The tenth actual source/control receipt must bind the unchanged audit and new exact-cache launcher separately."
  };
  check(out.tenth_bounded_revision.actual_control_binding.activation_authorized_by_this_layer===false&&out.tenth_failed_execution.audit_reached===false&&out.tenth_failed_execution.strict_invocations===0,"honest failed execution and no activation");
  const allowedTop=new Set(["status","base_source_commit","base_source_tree","counts","modules","required_public_declarations"]);
  for(const key of Object.keys(base))if(!allowedTop.has(key))check(same(out[key],base[key]),"unlisted top-level change "+key);
  check(Object.keys(out).length===Object.keys(base).length+2,"only two new history fields");
  const reverse=copy(out);
  for(const r of d.source_replacements){
    const m=reverse.modules.find(x=>x.module===r.module),old=beforeModules.get(r.module);
    for(const key of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches","publicDeclarations"])m[key]=copy(old[key]);
    for(const p of reverse.required_public_declarations.filter(p=>p.module===r.module)){
      p.source_blob=r.before_blob;p.line=base.required_public_declarations.find(x=>x.module===r.module&&x.name===p.name).line;
    }
  }
  reverse.counts.source_bytes=base.counts.source_bytes;reverse.status=base.status;
  reverse.base_source_commit=base.base_source_commit;reverse.base_source_tree=base.base_source_tree;
  delete reverse.tenth_failed_execution;delete reverse.tenth_bounded_revision;
  check(JSON.stringify(reverse,null,2)+"\n"===inputText,"complete exact inverse");
  const text=JSON.stringify(out,null,2)+"\n",digest=sha256(text);
  check(digest==="ebf11d8dc6a72033f3438c477303a95af25733eb4c7bbedb029bfbea69f654aa"&&utf8(text)===565015,"exact expected output");
  return {inventory:out,text,sha256:digest,expanded_inventory_published:false,receipt:{
    schema:"b88d-forest45-tenth-bounded-replay-v1",
    input_effective_sha256:"d76dfb7a175f6028af3466b50617cda18aadb43da70bb22470c20b2341057faa",
    delta_blob:"6f1a1a5fda1e5a9e5d0ed417437e8b175790901f",delta_sha256:sha256(deltaText),
    effective_inventory_sha256:digest,effective_inventory_utf8_bytes:utf8(text),implementation_source_bytes:505396,
    changed_source_owners:2,untouched_source_owners:43,public_source_rebindings:8,material_source_rebindings:0,
    changed_complete_public_headers:0,changed_complete_material_bodies:0,
    changed_source_line_counts:2,changed_public_positions:7,changed_nested_public_positions:7,
    scope:{owners:45,public:138,material_bodies:34,generated_members:20,fresh_roots:46},
    exact_full_inverse:true,all_protected_sections_exact:true,all_imports_and_modes_unchanged:true,
    all_other_top_level_fields_exact:true,all_material_source_records_exact:true,
    line_binding_scope:"Both source line counts grow by five. Seven of eight public positions grow by five in both metadata locations; the first CompleteLevel public position stays115. Complete header/body text remains unchanged.",
    historical_controls_preserved:true,separate_actual_control_binding_required:true,
    graph_recomputed:false,extra_fixtures:false,compiler_acceptance_claimed:false,expanded_inventory_published:false
  }};
}
