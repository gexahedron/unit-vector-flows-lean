function resolveForest45ThirteenthInventory(inputText, deltaText, sha256) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw new Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const utf8=s=>{let n=0;for(const c of s){const p=c.codePointAt(0);n+=p<128?1:p<2048?2:p<65536?3:4;}return n;};
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sha256==="function","exact texts and UTF8 SHA256 required");
  check(sha256(inputText)==="905f95e82f1e10f92d96833b72a2c838152a5b93010a5dfece0a3a742dea6edb","exact I12 input bytes, including all earlier WB readiness");
  check(sha256(deltaText)==="2fa8595dba1612d145dd5cc161a4a9b228b31d139ea14763ed22664f6b6d90e3","exact thirteenth bounded delta bytes");
  const base=JSON.parse(inputText),d=JSON.parse(deltaText),out=JSON.parse(inputText);
  check(d.schema==="b88d-forest45-thirteenth-bounded-source-revision-v1","schema");
  check(d.input_inventory_resolution.effective_sha256===sha256(inputText),"input linkage");
  check(base.modules.length===45&&base.required_public_declarations.length===138,"base scope");
  check(d.source_replacements.length===1,"one source only");
  const r=d.source_replacements[0],owner="JainFirst.Unconditional.ContinuationLevelClass.OriginalCompleteFilledLevelConvergence";
  check(r.module===owner,"fixed source owner");
  const old=base.modules.find(m=>m.module===owner),m=out.modules.find(m=>m.module===owner);
  check(old&&old.path===r.path&&old.sha===r.before_blob&&old.source_sha256===r.before_source_sha256,"old source identity");
  check(r.before_blob==="48eb5617b118ab329b0a4a6b97232330b3d11e0b"&&r.after_blob==="5a0d322eaca067790efe7b3cfbd22ff8fd1db77f","exact paired source identities");
  check(r.source_sha256==="cbe08985bcf405f1598a8b711b58555e4ed13a8fcafda2058a4d0dc5249d2c34"&&r.source_bytes===16142&&r.source_bytes-old.source_bytes===2,"new source hash and exact byte change");
  check(r.before_lines===old.lines&&r.lines===old.lines&&r.lines===298,"legacy split-LF inventory line count unchanged");
  check(["owner","machine","independent"].every(k=>/^[a-f0-9]{40}$/.test(r.reviews[k])),"paired source review identities");
  const expectedPublic=base.required_public_declarations.filter(p=>p.module===owner),pb=new Map(r.public_bindings.map(p=>[p.name,p]));
  check(expectedPublic.length===2&&pb.size===2&&r.public_bindings.length===2,"complete two-public binding");
  const positions=[104,258];
  for(let i=0;i<expectedPublic.length;i++){
    const p=expectedPublic[i],b=pb.get(p.name);
    check(b&&b.before_line===p.line&&b.line===p.line&&p.line===positions[i],"unchanged exact public position");
    check(b.source_header_sha256===p.source_header_sha256&&sha256(p.source_header)===b.source_header_sha256,"complete public header remains exact");
    check(!Object.hasOwn(b,"source_header"),"no replacement header in proof-only layer");
  }
  check(r.material_bindings.length===0,"no changed-owner materials");
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])
    check(base[field].filter(p=>p.module===owner).length===0,"owner has no material declarations");
  m.sha=r.after_blob;m.source_sha256=r.source_sha256;m.source_bytes=r.source_bytes;m.lines=r.lines;m.git_blob_computed=r.after_blob;m.git_blob_matches=true;
  const restoredModule=copy(m);
  for(const key of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches"])restoredModule[key]=copy(old[key]);
  check(same(restoredModule,old),"no unlisted module changes");
  check(same(m.publicDeclarations,old.publicDeclarations),"all nested public positions and kinds exact");
  let publicRebindings=0;
  for(const p of out.required_public_declarations.filter(p=>p.module===owner)){
    check(p.source_blob===r.before_blob&&pb.has(p.name),"old public source reference");
    p.source_blob=r.after_blob;publicRebindings++;
    const restored=copy(p);restored.source_blob=r.before_blob;
    check(same(restored,base.required_public_declarations.find(q=>q.module===owner&&q.name===p.name)),"only public source reference changes");
  }
  check(publicRebindings===2,"two public references only");
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(out.counts.source_bytes===506086&&d.scope.source_bytes===506086,"exact source total");
  const restoredCounts=copy(out.counts);restoredCounts.source_bytes=base.counts.source_bytes;
  check(same(restoredCounts,base.counts),"only source-byte count changes");
  check(d.scope.implementation_origins===45&&d.scope.required_public_declarations===138&&d.scope.required_theorems===118&&d.scope.required_public_definitions===19&&d.scope.required_public_structures===1&&d.scope.printed_material_bodies===34&&d.scope.required_generated_members===20&&d.scope.expected_own_fresh_roots===46,"scope unchanged");
  const beforeModules=new Map(base.modules.map(m=>[m.module,m]));
  for(const row of out.modules)if(row.module!==owner)check(same(row,beforeModules.get(row.module)),"other44 owners exact");
  const protectedKeys=["roots","topological_order","required_public_heads","known_generated_structure_members","existing_boundary_imports","prepared_root_stage","pin_binding","material_local_instances","acceptance_gates","controls_unchanged","eighth_failed_execution","eighth_bounded_revision","ninth_failed_execution","ninth_bounded_revision","tenth_failed_execution","tenth_bounded_revision","eleventh_failed_execution","eleventh_bounded_revision","eleventh_consumer_notation_readiness","twelfth_failed_execution","twelfth_bounded_revision"];
  check(same(Object.keys(d.unchanged.protected_sections_sha256),protectedKeys),"protected section list");
  for(const key of protectedKeys)check(same(out[key],base[key])&&sha256(JSON.stringify(base[key]))===d.unchanged.protected_sections_sha256[key],"protected field "+key);
  check(same(out.required_public_declarations.map(p=>[p.module,p.name,p.kind,p.line,p.source_header,p.source_header_sha256]),base.required_public_declarations.map(p=>[p.module,p.name,p.kind,p.line,p.source_header,p.source_header_sha256])),"all138 complete headers, kinds, order and coordinates exact");
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])
    check(same(out[field],base[field]),"all material source records/bodies/positions exact");
  check(!Object.hasOwn(base,"thirteenth_failed_execution")&&!Object.hasOwn(base,"thirteenth_bounded_revision"),"layer already applied");
  check(d.base_source_commit==="ccc97591e5f53ec0a58161ec3ab7d764ac4f9683"&&d.base_source_tree==="aa8543ea148f13ffa773a45d77a841813737b037","actual failed source base");
  out.status="Thirteenth one-source local-notation projection repair candidate; actual source/control binding, fresh execution and independent semantic acceptance remain required.";
  out.base_source_commit=d.base_source_commit;out.base_source_tree=d.base_source_tree;
  out.thirteenth_failed_execution=d.failed_execution;
  out.thirteenth_bounded_revision={
    schema:d.schema,input_inventory_resolution:d.input_inventory_resolution,bounded_delta_sha256:sha256(deltaText),expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),
    source_bytes:506086,changed_complete_public_headers:0,unchanged_complete_public_headers:138,unchanged_full_material_declarations:true,
    source_metadata_rebindings:{public:2,material:0,changed_public_positions:0,changed_public_headers:0},
    line_rebinding:d.line_rebinding,actual_control_binding:d.actual_control_binding,metadata_method:d.metadata_method,
    note:"Only the bounded implementation delta and pure resolver are published. All prior history, including I11 WB readiness and the twelfth repair, remains exact. The thirteenth actual source/control receipt must bind the unchanged audit and new exact-cache launcher separately."
  };
  check(out.thirteenth_bounded_revision.actual_control_binding.activation_authorized_by_this_layer===false&&out.thirteenth_failed_execution.audit_reached===false&&out.thirteenth_failed_execution.strict_invocations===0&&out.thirteenth_failed_execution.compiler_conclusion==="failure","honest failed provenance and no activation");
  const allowedTop=new Set(["status","base_source_commit","base_source_tree","counts","modules","required_public_declarations"]);
  for(const key of Object.keys(base))if(!allowedTop.has(key))check(same(out[key],base[key]),"unlisted top-level change "+key);
  check(Object.keys(out).length===Object.keys(base).length+2,"two new provenance fields only");
  const reverse=copy(out),rm=reverse.modules.find(m=>m.module===owner);
  for(const key of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches"])rm[key]=copy(old[key]);
  for(const p of reverse.required_public_declarations)if(p.module===owner)p.source_blob=r.before_blob;
  reverse.counts.source_bytes=base.counts.source_bytes;reverse.status=base.status;reverse.base_source_commit=base.base_source_commit;reverse.base_source_tree=base.base_source_tree;
  delete reverse.thirteenth_failed_execution;delete reverse.thirteenth_bounded_revision;
  check(JSON.stringify(reverse,null,2)+"\n"===inputText,"complete exact inverse including all I12 and WB readiness history");
  const text=JSON.stringify(out,null,2)+"\n",digest=sha256(text);
  check(digest==="8a420b1827b9a07231042a7ed2e8c056f9d1cc1262105ccfb8578c2b33f898cd"&&utf8(text)===586367,"exact output");
  return{inventory:out,text,sha256:digest,expanded_inventory_published:false,receipt:{
    schema:"b88d-forest45-thirteenth-bounded-replay-v1",
    input_effective_sha256:"905f95e82f1e10f92d96833b72a2c838152a5b93010a5dfece0a3a742dea6edb",
    delta_blob:"389e002d539af4d24cc66a3310400be16be352a1",delta_sha256:sha256(deltaText),
    effective_inventory_sha256:digest,effective_inventory_utf8_bytes:utf8(text),implementation_source_bytes:506086,
    changed_source_owners:1,untouched_source_owners:44,public_source_rebindings:2,material_source_rebindings:0,
    changed_complete_public_headers:0,changed_complete_material_bodies:0,changed_source_line_counts:0,changed_public_positions:0,changed_nested_public_positions:0,
    scope:{owners:45,public:138,material_bodies:34,generated_members:20,fresh_roots:46},
    exact_full_inverse:true,all_protected_sections_exact:true,all_imports_and_modes_unchanged:true,all_other_top_level_fields_exact:true,all_material_source_records_exact:true,
    line_binding_scope:"Legacy split-LF line count298, physical trimEnd count297, and declaration positions are unchanged. The proof receiver gains two grouping parentheses; source text is not claimed unchanged.",
    historical_controls_and_WB_readiness_preserved:true,separate_actual_control_binding_required:true,
    graph_recomputed:false,extra_fixtures:false,compiler_acceptance_claimed:false,expanded_inventory_published:false
  }};
}
