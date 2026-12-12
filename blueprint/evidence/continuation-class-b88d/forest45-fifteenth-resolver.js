function resolveForest45FifteenthInventory(inputText, deltaText, sha256) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw new Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const utf8=s=>{let n=0;for(const c of s){const p=c.codePointAt(0);n+=p<128?1:p<2048?2:p<65536?3:4;}return n;};
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sha256==="function","exact texts and UTF8 SHA256 required");
  check(sha256(inputText)==="1e7ad6ee75d3a7d85a35fc7b9b386c8dfb5cfb2123749909c072097d21c0791d"&&utf8(inputText)===592614,"exact I14 input");
  check(sha256(deltaText)==="cc73183299d2a081b8d1104bb4257035fbbda6b9ea9003d64205d17b15aa29e7","exact I15 diagnostic delta");
  const base=JSON.parse(inputText),d=JSON.parse(deltaText),out=JSON.parse(inputText);
  check(d.schema==="b88d-forest45-fifteenth-bounded-diagnostic-revision-v1","schema");
  check(d.input_inventory_resolution.effective_sha256===sha256(inputText),"input linkage");
  check(base.modules.length===45&&base.required_public_declarations.length===138&&d.source_replacements.length===1,"unchanged owner/public scope");
  const r=d.source_replacements[0],owner="JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalForestClassConservation";
  check(r.module===owner,"one fixed owner");
  const old=base.modules.find(x=>x.module===owner),m=out.modules.find(x=>x.module===owner);
  check(old&&old.path===r.path&&old.sha===r.before_blob&&old.source_sha256===r.before_source_sha256,"old source identity");
  check(r.before_blob==="8001d375786703fac5669136c99ba84dc9aa134a"&&r.after_blob==="3db4b48add7bb2b522efbe2537edb8dddf0453de","paired diagnostic identities");
  check(r.source_sha256==="19953af065935ef48902459dbb66fbfe85948e898db11666e3a9fd806338e60a"&&r.source_bytes===9836&&old.source_bytes===9803,"exact33-byte source change");
  check(r.before_lines===old.lines&&old.lines===181&&r.lines===182,"physical line convention");
  check(["owner","machine","independent"].every(k=>/^[a-f0-9]{40}$/.test(r.reviews[k])),"paired review identities");
  const pubs=base.required_public_declarations.filter(x=>x.module===owner);
  check(pubs.length===1&&r.public_bindings.length===1,"one public binding");
  const p0=pubs[0],b=r.public_bindings[0];
  check(b.name===p0.name&&p0.line===87&&b.before_line===87&&b.line===88,"theorem position only");
  check(b.complete_source_header_unchanged===true&&b.source_header_sha256===p0.source_header_sha256&&sha256(p0.source_header)===b.source_header_sha256&&b.source_header_sha256==="9c1b0d33c870d8ec0c076bbf82195f249f54c4f56f7ea13e1afff20fbd90709d","unchanged complete public header");
  const materials=base.material_local_instances.filter(x=>x.module===owner);
  check(materials.length===2&&r.material_bindings.length===2,"two local material bindings");
  for(let i=0;i<2;i++){
    const x=materials[i],b=r.material_bindings[i];
    check(b.field==="material_local_instances"&&x.line===[73,76][i]&&b.line===x.line&&b.kind===x.kind&&b.logical_source_name===x.logical_source_name,"unchanged local material identity/position");
    check(b.full_source_declaration_unchanged===true&&b.full_source_declaration_sha256===x.full_source_declaration_sha256&&sha256(x.full_source_declaration)===b.full_source_declaration_sha256,"complete instance body exact");
  }
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])check(base[field].filter(x=>x.module===owner).length===0,"no other owner material");
  check(old.publicDeclarations.length===1&&old.publicDeclarations[0].name===p0.name&&old.publicDeclarations[0].line===87,"nested public identity");
  Object.assign(m,{sha:r.after_blob,source_sha256:r.source_sha256,source_bytes:r.source_bytes,lines:r.lines,git_blob_computed:r.after_blob,git_blob_matches:true});m.publicDeclarations[0].line=88;
  const restoredM=copy(m);
  for(const k of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches","publicDeclarations"])restoredM[k]=copy(old[k]);
  check(same(restoredM,old)&&same(m.localSourceDeclarations,old.localSourceDeclarations),"no other module/import/private change");
  const p=out.required_public_declarations.find(x=>x.module===owner);
  check(p.source_blob===r.before_blob,"old public source");
  p.source_blob=r.after_blob;p.line=88;
  const restoredP=copy(p);restoredP.source_blob=p0.source_blob;restoredP.line=p0.line;
  check(same(restoredP,p0),"only public source and line changed");
  let rebound=0;
  for(const x of out.material_local_instances.filter(x=>x.module===owner)){
    check(x.source_blob===r.before_blob,"old material source");x.source_blob=r.after_blob;rebound++;
    const restored=copy(x);restored.source_blob=r.before_blob;
    check(same(restored,base.material_local_instances.find(q=>q.module===owner&&q.line===x.line)),"only material source reference");
  }
  check(rebound===2,"two material source rebindings");
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(out.counts.source_bytes===506700&&d.scope.source_bytes===506700,"exact source total");
  const restoredCounts=copy(out.counts);restoredCounts.source_bytes=base.counts.source_bytes;
  check(same(restoredCounts,base.counts),"only source byte count changed");
  check(d.scope.implementation_origins===45&&d.scope.required_public_declarations===138&&d.scope.required_theorems===118&&d.scope.required_public_definitions===19&&d.scope.required_public_structures===1&&d.scope.printed_material_bodies===34&&d.scope.required_generated_members===20&&d.scope.expected_own_fresh_roots===46,"same45/138/34/20/46");
  for(const x of out.modules)if(x.module!==owner)check(same(x,base.modules.find(y=>y.module===x.module)),"other44 owners exact");
  for(const x of out.required_public_declarations){
    const y=base.required_public_declarations.find(y=>y.name===x.name&&y.module===x.module);
    if(x.module!==owner)check(same(x,y),"other137 public records exact");
    check(x.source_header===y.source_header&&x.source_header_sha256===y.source_header_sha256,"all138 full headers unchanged");
  }
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])check(same(out[field],base[field]),"other material arrays exact");
  for(const x of out.material_local_instances)if(x.module!==owner)check(same(x,base.material_local_instances.find(y=>y.module===x.module&&y.line===x.line)),"other material records exact");
  const protectedKeys=["roots","topological_order","required_public_heads","known_generated_structure_members","existing_boundary_imports","prepared_root_stage","pin_binding","acceptance_gates","controls_unchanged","eighth_failed_execution","eighth_bounded_revision","ninth_failed_execution","ninth_bounded_revision","tenth_failed_execution","tenth_bounded_revision","eleventh_failed_execution","eleventh_bounded_revision","eleventh_consumer_notation_readiness","twelfth_failed_execution","twelfth_bounded_revision","thirteenth_failed_execution","thirteenth_bounded_revision","fourteenth_failed_execution","fourteenth_bounded_revision"];
  check(same(Object.keys(d.unchanged.protected_sections_sha256),protectedKeys),"protected sections");
  for(const k of protectedKeys)check(same(out[k],base[k])&&sha256(JSON.stringify(base[k]))===d.unchanged.protected_sections_sha256[k],"protected "+k);
  check(!Object.hasOwn(base,"fifteenth_failed_execution")&&!Object.hasOwn(base,"fifteenth_bounded_revision"),"not already applied");
  check(d.base_source_commit==="f80a79fcadecdedfc8d07fcbf636192ab8349f7f"&&d.base_source_tree==="231694a1c9d3a25893b9c199849ee569aabcc589","actual failed I14 source");
  out.status="Fifteenth declaration-scoped diagnostic-only candidate; exact instance error remains to be exposed. All mathematical contracts and proof gates remain unchanged and unaccepted.";
  out.base_source_commit=d.base_source_commit;out.base_source_tree=d.base_source_tree;out.fifteenth_failed_execution=d.failed_execution;
  out.fifteenth_bounded_revision={
    schema:d.schema,input_inventory_resolution:d.input_inventory_resolution,bounded_delta_sha256:sha256(deltaText),expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),source_bytes:506700,
    diagnostic_only:true,missing_instance_identified:false,changed_complete_public_headers:0,unchanged_complete_public_headers:138,unchanged_full_theorem_proof:true,unchanged_full_material_declarations:true,
    source_metadata_rebindings:{public:1,material:2,changed_public_positions:1,changed_material_positions:0,changed_public_headers:0},
    line_rebinding:d.line_rebinding,actual_control_binding:d.actual_control_binding,metadata_method:d.metadata_method,
    note:"Only the bounded diagnostic delta and pure resolver are published. All prior history, including I14, remains exact. A separate actual I15 source/control binding and real next execution are required. This layer identifies no missing class and claims no source repair or acceptance."
  };
  check(out.fifteenth_bounded_revision.actual_control_binding.activation_authorized_by_this_layer===false&&d.failed_execution.audit_reached===false&&d.failed_execution.strict_invocations===0&&d.failed_execution.compiler_conclusion==="failure","no activation or acceptance");
  const allowedTop=new Set(["status","base_source_commit","base_source_tree","counts","modules","required_public_declarations","material_local_instances"]);
  for(const k of Object.keys(base))if(!allowedTop.has(k))check(same(out[k],base[k]),"other top-level field "+k);
  check(Object.keys(out).length===Object.keys(base).length+2,"only two new provenance fields");
  const reverse=copy(out),rm=reverse.modules.find(x=>x.module===owner),rp=reverse.required_public_declarations.find(x=>x.module===owner);
  for(const k of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches","publicDeclarations"])rm[k]=copy(old[k]);
  rp.source_blob=p0.source_blob;rp.line=p0.line;
  for(const x of reverse.material_local_instances)if(x.module===owner)x.source_blob=r.before_blob;
  reverse.counts.source_bytes=base.counts.source_bytes;reverse.status=base.status;reverse.base_source_commit=base.base_source_commit;reverse.base_source_tree=base.base_source_tree;
  delete reverse.fifteenth_failed_execution;delete reverse.fifteenth_bounded_revision;
  check(JSON.stringify(reverse,null,2)+"\n"===inputText,"complete exact inverse and prior history");
  const text=JSON.stringify(out,null,2)+"\n",digest=sha256(text);
  check(digest==="710c64c189afeb0dfee6cb07354bfc1ea5f5c5126defb981922f0982f0938f2d"&&utf8(text)===599165,"exact output binding");
  return{inventory:out,text,sha256:digest,expanded_inventory_published:false,receipt:{
    schema:"b88d-forest45-fifteenth-bounded-replay-v1",input_effective_sha256:sha256(inputText),delta_blob:"eddd7ddddb3bb4abe4cb8d699947041121a98428",delta_sha256:sha256(deltaText),
    effective_inventory_sha256:digest,effective_inventory_utf8_bytes:utf8(text),implementation_source_bytes:506700,changed_source_owners:1,untouched_source_owners:44,
    public_source_rebindings:1,material_source_rebindings:2,changed_complete_public_headers:0,changed_complete_material_bodies:0,changed_source_line_counts:1,changed_public_positions:1,changed_nested_public_positions:1,changed_material_positions:0,
    scope:{owners:45,public:138,material_bodies:34,generated_members:20,fresh_roots:46},exact_full_inverse:true,all_protected_sections_exact:true,all_imports_and_modes_unchanged:true,
    all_other_top_level_fields_exact:true,all_material_declarations_exact:true,all_complete_public_headers_exact:true,
    line_binding_scope:"Physical line181 becomes182; theorem87 becomes88 in both arrays; local material instances73/76 stay fixed. Only the scoped error-printer option is inserted; all theorem/proof bytes remain exact.",
    historical_controls_and_WB_readiness_preserved:true,separate_actual_control_binding_required:true,graph_recomputed:false,extra_fixtures:false,
    diagnostic_only:true,missing_instance_identified:false,proof_repair_claimed:false,compiler_acceptance_claimed:false,expanded_inventory_published:false
  }};
}
