function resolveForest45FourteenthInventory(inputText, deltaText, sha256) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw new Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const utf8=s=>{let n=0;for(const c of s){const p=c.codePointAt(0);n+=p<128?1:p<2048?2:p<65536?3:4;}return n;};
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sha256==="function","exact texts and UTF8 SHA256 required");
  check(sha256(inputText)==="8a420b1827b9a07231042a7ed2e8c056f9d1cc1262105ccfb8578c2b33f898cd"&&utf8(inputText)===586367,"exact I13 input bytes");
  check(sha256(deltaText)==="cc50c5f40aa500cda59d66da61f8fdf7cb5776621062789690678b666ac4c3a7","exact fourteenth bounded delta");
  const base=JSON.parse(inputText),d=JSON.parse(deltaText),out=JSON.parse(inputText);
  check(d.schema==="b88d-forest45-fourteenth-bounded-source-revision-v1","schema");
  check(d.input_inventory_resolution.effective_sha256===sha256(inputText),"input linkage");
  check(base.modules.length===45&&base.required_public_declarations.length===138,"base scope");
  check(d.source_replacements.length===1,"one source owner only");
  const r=d.source_replacements[0],owner="JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalForestClassConservation";
  check(r.module===owner,"fixed owner");
  const old=base.modules.find(m=>m.module===owner),m=out.modules.find(m=>m.module===owner);
  check(old&&old.path===r.path&&old.sha===r.before_blob&&old.source_sha256===r.before_source_sha256,"old source identity");
  check(r.before_blob==="51c241eb79cf3938e570eb190689355200d625f1"&&r.after_blob==="8001d375786703fac5669136c99ba84dc9aa134a","exact paired source identities");
  check(r.source_sha256==="cc0834866a07dd1edc592660aa5fb90f505411947464b12e9baeca2d5355ff6c"&&r.source_bytes===9803&&r.source_bytes-old.source_bytes===581,"new source metrics");
  check(r.before_lines===old.lines&&old.lines===167&&r.lines===181,"physical line metric and fourteen-line change");
  check(["owner","machine","independent"].every(k=>/^[a-f0-9]{40}$/.test(r.reviews[k])),"paired review identities");
  const expectedPublic=base.required_public_declarations.filter(p=>p.module===owner);
  check(expectedPublic.length===1&&r.public_bindings.length===1,"one public binding");
  const b=r.public_bindings[0],p0=expectedPublic[0];
  check(b.name===p0.name&&p0.line===87&&b.before_line===87&&b.line===87,"same theorem and position");
  check(b.before_source_header===p0.source_header&&b.before_source_header_sha256===p0.source_header_sha256&&sha256(b.before_source_header)===p0.source_header_sha256,"complete old header exact");
  check(sha256(b.source_header)===b.source_header_sha256&&b.source_header_sha256==="9c1b0d33c870d8ec0c076bbf82195f249f54c4f56f7ea13e1afff20fbd90709d","complete annotated header bound");
  const beforeSum="            (∑ j : Fin (A.length+1),\n              signedSquareClass (stripLabels Low Uret) false true\n                (A.matchedLevelSquare C j)\n                (fun x ↦ (A.matchedLevelSquare_labels C j x).1)\n                (fun x ↦ (A.matchedLevelSquare_labels C j x).2)) +";
  const afterSum="            ((∑ j : Fin (A.length+1),\n              signedSquareClass (stripLabels Low Uret) false true\n                (A.matchedLevelSquare C j)\n                (fun x ↦ (A.matchedLevelSquare_labels C j x).1)\n                (fun x ↦ (A.matchedLevelSquare_labels C j x).2)) :\n              PolygonClass (TopCat.of Target) (stripLabels Low Uret)) +";
  check(b.before_source_header.split(beforeSum).length===2&&b.source_header.split(afterSum).length===2&&b.before_source_header.replace(beforeSum,afterSum)===b.source_header&&b.source_header.replace(afterSum,beforeSum)===b.before_source_header,"sole original codomain header annotation/inverse");
  const expectedMaterials=base.material_local_instances.filter(p=>p.module===owner);
  check(expectedMaterials.length===2&&r.material_bindings.length===2,"two local material source bindings");
  for(let i=0;i<2;i++){
    const q=expectedMaterials[i],mb=r.material_bindings[i];
    check(mb.field==="material_local_instances"&&q.line===[73,76][i]&&mb.line===q.line&&mb.kind===q.kind&&mb.logical_source_name===q.logical_source_name,"exact local instance identity/position");
    check(mb.full_source_declaration_unchanged===true&&mb.full_source_declaration_sha256===q.full_source_declaration_sha256&&sha256(q.full_source_declaration)===mb.full_source_declaration_sha256,"complete local instance body unchanged");
  }
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])
    check(base[field].filter(p=>p.module===owner).length===0,"no other owner materials");
  m.sha=r.after_blob;m.source_sha256=r.source_sha256;m.source_bytes=r.source_bytes;m.lines=r.lines;m.git_blob_computed=r.after_blob;m.git_blob_matches=true;
  const restoredModule=copy(m);
  for(const key of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches"])restoredModule[key]=copy(old[key]);
  check(same(restoredModule,old),"no unlisted module changes");
  check(same(m.publicDeclarations,old.publicDeclarations)&&same(m.localSourceDeclarations,old.localSourceDeclarations),"nested declaration metadata unchanged");
  const p=out.required_public_declarations.find(p=>p.module===owner);
  check(p.source_blob===r.before_blob,"old public reference");
  p.source_blob=r.after_blob;p.source_header=b.source_header;p.source_header_sha256=b.source_header_sha256;
  const restoredPublic=copy(p);restoredPublic.source_blob=p0.source_blob;restoredPublic.source_header=p0.source_header;restoredPublic.source_header_sha256=p0.source_header_sha256;
  check(same(restoredPublic,p0),"only public source/header text/hash change");
  let materialRebindings=0;
  for(const q of out.material_local_instances.filter(q=>q.module===owner)){
    check(q.source_blob===r.before_blob,"old instance source");q.source_blob=r.after_blob;materialRebindings++;
    const restored=copy(q);restored.source_blob=r.before_blob;
    check(same(restored,base.material_local_instances.find(v=>v.module===owner&&v.line===q.line)),"only material source reference changes");
  }
  check(materialRebindings===2,"two material references rebound");
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(out.counts.source_bytes===506667&&d.scope.source_bytes===506667,"exact implementation byte total");
  const restoredCounts=copy(out.counts);restoredCounts.source_bytes=base.counts.source_bytes;
  check(same(restoredCounts,base.counts),"only source byte count changes");
  check(d.scope.implementation_origins===45&&d.scope.required_public_declarations===138&&d.scope.required_theorems===118&&d.scope.required_public_definitions===19&&d.scope.required_public_structures===1&&d.scope.printed_material_bodies===34&&d.scope.required_generated_members===20&&d.scope.expected_own_fresh_roots===46,"unchanged complete scope");
  const beforeModules=new Map(base.modules.map(m=>[m.module,m]));
  for(const row of out.modules)if(row.module!==owner)check(same(row,beforeModules.get(row.module)),"other44 owners exact");
  for(const q of out.required_public_declarations)if(q.module!==owner)check(same(q,base.required_public_declarations.find(v=>v.name===q.name&&v.module===q.module)),"other137 complete public records exact");
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])check(same(out[field],base[field]),"other material arrays exact");
  for(const q of out.material_local_instances)if(q.module!==owner)check(same(q,base.material_local_instances.find(v=>v.module===q.module&&v.line===q.line)),"other local instance records exact");
  const protectedKeys=["roots","topological_order","required_public_heads","known_generated_structure_members","existing_boundary_imports","prepared_root_stage","pin_binding","acceptance_gates","controls_unchanged","eighth_failed_execution","eighth_bounded_revision","ninth_failed_execution","ninth_bounded_revision","tenth_failed_execution","tenth_bounded_revision","eleventh_failed_execution","eleventh_bounded_revision","eleventh_consumer_notation_readiness","twelfth_failed_execution","twelfth_bounded_revision","thirteenth_failed_execution","thirteenth_bounded_revision"];
  check(same(Object.keys(d.unchanged.protected_sections_sha256),protectedKeys),"protected section list");
  for(const key of protectedKeys)check(same(out[key],base[key])&&sha256(JSON.stringify(base[key]))===d.unchanged.protected_sections_sha256[key],"protected field "+key);
  check(!Object.hasOwn(base,"fourteenth_failed_execution")&&!Object.hasOwn(base,"fourteenth_bounded_revision"),"layer already applied");
  check(d.base_source_commit==="433ed432389a3c7903c5d7037dca007e15ad916e"&&d.base_source_tree==="c0bde324b8b28753b964c3b78ba09d0a903a8f86","actual failed source base");
  out.status="Fourteenth one-source conservation-consumer elaboration repair candidate; actual source/control binding, fresh execution and independent semantic acceptance remain required.";
  out.base_source_commit=d.base_source_commit;out.base_source_tree=d.base_source_tree;out.fourteenth_failed_execution=d.failed_execution;
  out.fourteenth_bounded_revision={
    schema:d.schema,input_inventory_resolution:d.input_inventory_resolution,bounded_delta_sha256:sha256(deltaText),expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),
    source_bytes:506667,changed_complete_public_headers:1,unchanged_complete_public_headers:137,changed_header_is_original_codomain_annotation:true,unchanged_full_material_declarations:true,
    source_metadata_rebindings:{public:1,material:2,changed_public_positions:0,changed_material_positions:0,changed_public_headers:1},
    line_rebinding:d.line_rebinding,actual_control_binding:d.actual_control_binding,metadata_method:d.metadata_method,
    note:"Only the bounded implementation delta and pure resolver are published. All prior history, including I11 WB readiness and I13, remains exact. The one header annotation is explicitly rebound; both anonymous instance bodies remain exact. The fourteenth actual source/control receipt is separate."
  };
  check(out.fourteenth_bounded_revision.actual_control_binding.activation_authorized_by_this_layer===false&&out.fourteenth_failed_execution.audit_reached===false&&out.fourteenth_failed_execution.strict_invocations===0&&out.fourteenth_failed_execution.compiler_conclusion==="failure","honest failed provenance and no activation");
  const allowedTop=new Set(["status","base_source_commit","base_source_tree","counts","modules","required_public_declarations","material_local_instances"]);
  for(const key of Object.keys(base))if(!allowedTop.has(key))check(same(out[key],base[key]),"unlisted top-level change "+key);
  check(Object.keys(out).length===Object.keys(base).length+2,"two new provenance fields only");
  const reverse=copy(out),rm=reverse.modules.find(m=>m.module===owner);
  for(const key of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches"])rm[key]=copy(old[key]);
  const rp=reverse.required_public_declarations.find(p=>p.module===owner);
  rp.source_blob=p0.source_blob;rp.source_header=p0.source_header;rp.source_header_sha256=p0.source_header_sha256;
  for(const q of reverse.material_local_instances)if(q.module===owner)q.source_blob=r.before_blob;
  reverse.counts.source_bytes=base.counts.source_bytes;reverse.status=base.status;reverse.base_source_commit=base.base_source_commit;reverse.base_source_tree=base.base_source_tree;
  delete reverse.fourteenth_failed_execution;delete reverse.fourteenth_bounded_revision;
  check(JSON.stringify(reverse,null,2)+"\n"===inputText,"complete exact inverse including all old history");
  const text=JSON.stringify(out,null,2)+"\n",digest=sha256(text);
  check(digest==="1e7ad6ee75d3a7d85a35fc7b9b386c8dfb5cfb2123749909c072097d21c0791d"&&utf8(text)===592614,"exact output");
  return{inventory:out,text,sha256:digest,expanded_inventory_published:false,receipt:{
    schema:"b88d-forest45-fourteenth-bounded-replay-v1",input_effective_sha256:sha256(inputText),
    delta_blob:"3deb16cf87c704f3b17728cec32a3a4dd96786ed",delta_sha256:sha256(deltaText),effective_inventory_sha256:digest,effective_inventory_utf8_bytes:utf8(text),implementation_source_bytes:506667,
    changed_source_owners:1,untouched_source_owners:44,public_source_rebindings:1,material_source_rebindings:2,
    changed_complete_public_headers:1,changed_complete_material_bodies:0,changed_source_line_counts:1,changed_public_positions:0,changed_material_positions:0,
    scope:{owners:45,public:138,material_bodies:34,generated_members:20,fresh_roots:46},exact_full_inverse:true,all_protected_sections_exact:true,
    all_imports_and_modes_unchanged:true,all_other_top_level_fields_exact:true,all_material_declarations_exact:true,
    line_binding_scope:"Physical owner line metric167 becomes181; theorem87 and two local instances73/76 remain fixed. One source-header codomain annotation is honestly rebound; proof text changes are not called identical.",
    historical_controls_and_WB_readiness_preserved:true,separate_actual_control_binding_required:true,graph_recomputed:false,extra_fixtures:false,compiler_acceptance_claimed:false,expanded_inventory_published:false
  }};
}
