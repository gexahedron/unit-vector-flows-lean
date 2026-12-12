function resolveForest45EleventhInventory(inputText, deltaText, sha256) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw new Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const utf8=s=>{let n=0;for(const c of s){const p=c.codePointAt(0);n+=p<128?1:p<2048?2:p<65536?3:4;}return n;};
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sha256==="function","exact texts and UTF8 SHA256 required");
  check(sha256(inputText)==="ebf11d8dc6a72033f3438c477303a95af25733eb4c7bbedb029bfbea69f654aa","exact I10 input bytes");
  check(sha256(deltaText)==="00a169a1ae3a789216ec96abcf36c3d29ca1c4a963e55fb706313bfdd11e62b0","exact eleventh bounded delta bytes");
  const base=JSON.parse(inputText),d=JSON.parse(deltaText),out=JSON.parse(inputText);
  check(d.schema==="b88d-forest45-eleventh-bounded-source-revision-v1","schema");
  check(d.input_inventory_resolution.effective_sha256===sha256(inputText),"input linkage");
  check(base.modules.length===45&&base.required_public_declarations.length===138,"base scope");
  check(d.source_replacements.length===2,"two sources only");
  const allowed=["ActualCollaredForestClassTransfer","OriginalCompleteLevelReadback"].map(x=>"JainFirst.Unconditional.ContinuationLevelClass."+x);
  const replacements=new Map(d.source_replacements.map(r=>[r.module,r]));
  check(replacements.size===2&&allowed.every(m=>replacements.has(m)),"two fixed source owners");
  const beforeModules=new Map(base.modules.map(m=>[m.module,m]));
  const headerProofEdits=[{"before":"        (forestTransferLowerSubset G edge hRef upper hUpper a W clock hLower)","after":"        (show ∀ c, lo c ⊆ Low from by\n          intro c\n          rw [hLower c]\n          exact physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _)"},{"before":"        (forestTransferLowerSubset G edge hRef upper hUpper a W (clocks j) (hLevelLower j))","after":"        (show ∀ c, levelLower j c ⊆ Low from by\n          intro c\n          rw [hLevelLower j c]\n          exact physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _)"}];
  const expectedLines={
    actual_collared_forest_conservation_iff_coefficient:107,
    eventually_actual_collared_forest_conservation_of_coefficient:209,
    filled_level_values_off_after_refinement:115,
    complete_state_other_level_cuts_avoid_bounded_test:177,
    complete_state_root_cut_shrinks_in_level:219,
    complete_state_root_cuts_avoid_compact_test:249,
    complete_state_compact_level_readback:283,
    complete_state_level_values_away:313
  };
  let publicRebindings=0,publicPositionChanges=0,nestedPositionChanges=0,changedHeaders=0;
  for(const r of d.source_replacements){
    const old=beforeModules.get(r.module),m=out.modules.find(x=>x.module===r.module);
    check(old&&old.path===r.path&&old.sha===r.before_blob&&old.source_sha256===r.before_source_sha256,"old source identity");
    check(/^[a-f0-9]{40}$/.test(r.after_blob)&&/^[a-f0-9]{64}$/.test(r.source_sha256),"new source hashes");
    const collared=r.module.endsWith(".ActualCollaredForestClassTransfer");
    check(Number.isSafeInteger(r.source_bytes)&&r.source_bytes>0&&r.before_lines===old.lines&&r.lines===old.lines+(collared?16:2),"source metrics and exact physical line increase");
    check(r.reviews.owner&&r.reviews.independent,"paired source reviews");
    const expectedPublic=base.required_public_declarations.filter(p=>p.module===r.module);
    const pb=new Map(r.public_bindings.map(p=>[p.name,p]));
    check(pb.size===r.public_bindings.length&&pb.size===expectedPublic.length,"complete public map");
    for(const p of expectedPublic){
      const b=pb.get(p.name);
      check(b&&b.before_line===p.line&&b.before_source_header_sha256===p.source_header_sha256&&sha256(p.source_header)===b.before_source_header_sha256,"complete old public header");
      let expectedHeader=p.source_header;
      if(collared){
        for(const edit of headerProofEdits){
          check(expectedHeader.split(edit.before).length-1===1,"one exact public proof argument per header");
          expectedHeader=expectedHeader.replace(edit.before,edit.after);
        }
        check(typeof b.source_header==="string"&&b.source_header===expectedHeader,"exact inline proof header");
      }else check(!Object.hasOwn(b,"source_header"),"unchanged CompleteLevel full header");
      check(sha256(expectedHeader)===b.source_header_sha256,"complete new public header hash");
      check(b.line===expectedLines[p.name.split(".").pop()],"exact public position rebind");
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
      if(Object.hasOwn(b,"source_header")){
        check(b.source_header!==before.source_header,"changed header must differ");
        p.source_header=b.source_header;p.source_header_sha256=b.source_header_sha256;changedHeaders++;
      }
      const restoredPublic=copy(p);
      for(const key of ["source_blob","line","source_header","source_header_sha256"])restoredPublic[key]=before[key];
      check(same(restoredPublic,before),"unlisted public field changed");
    }
  }
  check(publicRebindings===8&&publicPositionChanges===5&&nestedPositionChanges===5&&changedHeaders===2,"exact eight public rebindings/five positions/two proof headers");
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(out.counts.source_bytes===506051&&d.scope.source_bytes===506051,"source total");
  const restoredCounts=copy(out.counts);restoredCounts.source_bytes=base.counts.source_bytes;
  check(same(restoredCounts,base.counts),"count other than source bytes changed");
  check(d.scope.implementation_origins===45&&d.scope.required_public_declarations===138&&d.scope.required_theorems===118&&d.scope.required_public_definitions===19&&d.scope.required_public_structures===1&&d.scope.printed_material_bodies===34&&d.scope.required_generated_members===20&&d.scope.expected_own_fresh_roots===46,"scope unchanged");
  for(const m of out.modules)if(!replacements.has(m.module))check(same(m,beforeModules.get(m.module)),"other43 owners");
  const protectedKeys=["roots","topological_order","required_public_heads","known_generated_structure_members","existing_boundary_imports","prepared_root_stage","pin_binding","material_local_instances","acceptance_gates","controls_unchanged","eighth_failed_execution","eighth_bounded_revision","ninth_failed_execution","ninth_bounded_revision","tenth_failed_execution","tenth_bounded_revision"];
  check(same(Object.keys(d.unchanged.protected_sections_sha256),protectedKeys),"protected field list");
  for(const key of protectedKeys)check(same(out[key],base[key])&&sha256(JSON.stringify(base[key]))===d.unchanged.protected_sections_sha256[key],"protected field "+key);
  check(same(out.required_public_declarations.map(p=>[p.module,p.name,p.kind]),base.required_public_declarations.map(p=>[p.module,p.name,p.kind])),"all138 public names/kinds/order");
  const unchangedHeaderRows=out.required_public_declarations.filter(p=>p.module!==allowed[0]);
  check(unchangedHeaderRows.length===136&&unchangedHeaderRows.every(p=>{
    const old=base.required_public_declarations.find(q=>q.module===p.module&&q.name===p.name);
    return p.source_header===old.source_header&&p.source_header_sha256===old.source_header_sha256;
  }),"other136 complete headers exact");
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])
    check(same(out[field],base[field]),"all material source records/bodies/positions exact");
  check(!Object.hasOwn(base,"eleventh_failed_execution")&&!Object.hasOwn(base,"eleventh_bounded_revision"),"layer already applied");
  out.status="Eleventh two-source visibility/readback repair candidate; actual source/control binding, fresh execution and independent semantic acceptance remain required.";
  out.base_source_commit=d.base_source_commit;out.base_source_tree=d.base_source_tree;
  out.eleventh_failed_execution=d.failed_execution;
  out.eleventh_bounded_revision={
    schema:d.schema,input_inventory_resolution:d.input_inventory_resolution,bounded_delta_sha256:sha256(deltaText),expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),
    source_bytes:506051,changed_complete_public_headers:2,unchanged_other_complete_public_headers:136,changed_headers_are_proof_arguments_only:true,unchanged_full_material_declarations:true,
    source_metadata_rebindings:{public:8,material:0,changed_public_positions:5,changed_public_headers:2},
    line_rebinding:d.line_rebinding,actual_control_binding:d.actual_control_binding,metadata_method:d.metadata_method,
    note:"Only the bounded implementation delta and pure resolver are published. All prior control/source records remain history. The eleventh actual source/control receipt must bind the unchanged audit and new exact-cache launcher separately."
  };
  check(out.eleventh_bounded_revision.actual_control_binding.activation_authorized_by_this_layer===false&&out.eleventh_failed_execution.audit_reached===false&&out.eleventh_failed_execution.strict_invocations===0,"honest failed execution and no activation");
  const allowedTop=new Set(["status","base_source_commit","base_source_tree","counts","modules","required_public_declarations"]);
  for(const key of Object.keys(base))if(!allowedTop.has(key))check(same(out[key],base[key]),"unlisted top-level change "+key);
  check(Object.keys(out).length===Object.keys(base).length+2,"only two new history fields");
  const reverse=copy(out);
  for(const r of d.source_replacements){
    const m=reverse.modules.find(x=>x.module===r.module),old=beforeModules.get(r.module);
    for(const key of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches","publicDeclarations"])m[key]=copy(old[key]);
    for(const p of reverse.required_public_declarations.filter(p=>p.module===r.module)){
      const old=base.required_public_declarations.find(x=>x.module===r.module&&x.name===p.name);
      for(const key of ["source_blob","line","source_header","source_header_sha256"])p[key]=old[key];
    }
  }
  reverse.counts.source_bytes=base.counts.source_bytes;reverse.status=base.status;
  reverse.base_source_commit=base.base_source_commit;reverse.base_source_tree=base.base_source_tree;
  delete reverse.eleventh_failed_execution;delete reverse.eleventh_bounded_revision;
  check(JSON.stringify(reverse,null,2)+"\n"===inputText,"complete exact inverse");
  const text=JSON.stringify(out,null,2)+"\n",digest=sha256(text);
  check(digest==="cc6aca079b48a818975288143ae983c74fb68e181ddc902b59ce9117cf4efdd1"&&utf8(text)===572334,"exact expected output");
  return {inventory:out,text,sha256:digest,expanded_inventory_published:false,receipt:{
    schema:"b88d-forest45-eleventh-bounded-replay-v1",
    input_effective_sha256:"ebf11d8dc6a72033f3438c477303a95af25733eb4c7bbedb029bfbea69f654aa",
    delta_blob:"0130e7dfefdc4ce53c7f9f12ed7676f52f10970a",delta_sha256:sha256(deltaText),
    effective_inventory_sha256:digest,effective_inventory_utf8_bytes:utf8(text),implementation_source_bytes:506051,
    changed_source_owners:2,untouched_source_owners:43,public_source_rebindings:8,material_source_rebindings:0,
    changed_complete_public_headers:2,changed_complete_material_bodies:0,
    changed_source_line_counts:2,changed_public_positions:5,changed_nested_public_positions:5,
    scope:{owners:45,public:138,material_bodies:34,generated_members:20,fresh_roots:46},
    exact_full_inverse:true,all_protected_sections_exact:true,all_imports_and_modes_unchanged:true,
    all_other_top_level_fields_exact:true,all_material_source_records_exact:true,
    line_binding_scope:"Collared grows16 physical lines and CompleteLevel grows2. Five of eight public positions change in both metadata locations. Exactly two Collared complete headers replace private-helper containment proof arguments; all other136 public headers and all material records remain exact.",
    historical_controls_preserved:true,separate_actual_control_binding_required:true,
    graph_recomputed:false,extra_fixtures:false,compiler_acceptance_claimed:false,expanded_inventory_published:false
  }};
}
