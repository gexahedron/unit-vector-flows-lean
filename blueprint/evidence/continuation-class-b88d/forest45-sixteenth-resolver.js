function resolveForest45SixteenthInventory(inputText, deltaText, sha256) {
  "use strict";
  const check=(v,m)=>{if(!v)throw new Error(m);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),copy=x=>JSON.parse(JSON.stringify(x));
  const utf8=s=>{let n=0;for(const c of s){const p=c.codePointAt(0);n+=p<128?1:p<2048?2:p<65536?3:4;}return n;};
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sha256==="function","exact texts and UTF8 SHA256 required");
  check(sha256(inputText)==="710c64c189afeb0dfee6cb07354bfc1ea5f5c5126defb981922f0982f0938f2d"&&utf8(inputText)===599165,"exact I15 input");
  check(sha256(deltaText)==="8902be14b53be1440a1a4e790bd3f172c83a7d736231ed1d0c3499a45ed2f248","exact I16 delta");
  const base=JSON.parse(inputText),d=JSON.parse(deltaText),out=JSON.parse(inputText);
  check(d.schema==="b88d-forest45-sixteenth-bounded-label-annotation-revision-v1"&&d.input_inventory_resolution.effective_sha256===sha256(inputText),"schema and input linkage");
  check(base.modules.length===45&&base.required_public_declarations.length===138&&d.source_replacements.length===1,"unchanged owner/public scope");
  const r=d.source_replacements[0],owner="JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalForestClassConservation";
  check(r.module===owner,"one fixed owner");
  const old=base.modules.find(x=>x.module===owner),m=out.modules.find(x=>x.module===owner);
  check(old&&old.path===r.path&&old.sha===r.before_blob&&old.source_sha256===r.before_source_sha256,"old source identity");
  check(r.before_blob==="3db4b48add7bb2b522efbe2537edb8dddf0453de"&&r.after_blob==="70f8f655cbe1759c9d83c4085255a0d39d9a1183","paired source identities");
  check(r.source_sha256==="0dfa679520fcbb32eed231380f6d5250ed9ac1cee90b05daf7d7567dcbfbdd80"&&r.source_bytes===9851&&old.source_bytes===9836,"exact15-byte source change");
  check(r.before_lines===182&&r.lines===182&&old.lines===182,"unchanged physical line convention");
  check(["owner","machine","independent","claims_independent","claims_machine"].every(k=>/^[a-f0-9]{40}$/.test(r.reviews[k])),"paired source reviews");
  const pubs=base.required_public_declarations.filter(x=>x.module===owner);
  check(pubs.length===1&&r.public_bindings.length===1,"one public binding");
  const p0=pubs[0],b=r.public_bindings[0],before="∑ j,X.trees.coefficientNodeClass",after=before+" (high := Uret)";
  check(b.name===p0.name&&p0.line===88&&b.before_line===88&&b.line===88,"unchanged public position");
  check(b.complete_source_header_unchanged===false&&same(b.edit,{before,after,occurrences:1}),"honest source-header edit");
  check(b.before_source_header_sha256===p0.source_header_sha256&&sha256(p0.source_header)==="9c1b0d33c870d8ec0c076bbf82195f249f54c4f56f7ea13e1afff20fbd90709d","complete old header");
  check(p0.source_header.split(before).length===2&&b.source_header.split(after).length===2&&p0.source_header.replace(before,after)===b.source_header&&b.source_header.replace(after,before)===p0.source_header,"complete header exact forward/inverse");
  check(b.source_header_sha256==="d4d172e247cfe53ac200b9ae4470981dfd823607872de5362213b351963d96a7"&&sha256(b.source_header)===b.source_header_sha256,"complete new header includes nested assignment");
  const materials=base.material_local_instances.filter(x=>x.module===owner);
  check(materials.length===2&&r.material_bindings.length===2,"two local material bindings");
  for(let i=0;i<2;i++){
    const x=materials[i],b=r.material_bindings[i];
    check(b.field==="material_local_instances"&&x.line===[73,76][i]&&b.line===x.line&&b.kind===x.kind&&b.logical_source_name===x.logical_source_name,"unchanged local material identity/position");
    check(b.full_source_declaration_unchanged===true&&b.full_source_declaration_sha256===x.full_source_declaration_sha256&&sha256(x.full_source_declaration)===b.full_source_declaration_sha256,"complete instance body unchanged");
  }
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])check(base[field].filter(x=>x.module===owner).length===0,"no other owner material");
  check(old.publicDeclarations.length===1&&old.publicDeclarations[0].name===p0.name&&old.publicDeclarations[0].line===88,"nested public identity/position");
  Object.assign(m,{sha:r.after_blob,source_sha256:r.source_sha256,source_bytes:r.source_bytes,git_blob_computed:r.after_blob,git_blob_matches:true});
  const restoredM=copy(m);
  for(const k of ["sha","source_sha256","source_bytes","git_blob_computed","git_blob_matches"])restoredM[k]=copy(old[k]);
  check(same(restoredM,old),"no other module/import/line/private change");
  const p=out.required_public_declarations.find(x=>x.module===owner);
  check(p.source_blob===r.before_blob,"old public source");
  Object.assign(p,{source_blob:r.after_blob,source_header:b.source_header,source_header_sha256:b.source_header_sha256});
  const restoredP=copy(p);
  for(const k of ["source_blob","source_header","source_header_sha256"])restoredP[k]=p0[k];
  check(same(restoredP,p0),"only public source/header/hash changed");
  let rebound=0;
  for(const x of out.material_local_instances.filter(x=>x.module===owner)){
    check(x.source_blob===r.before_blob,"old material source");x.source_blob=r.after_blob;rebound++;
    const restored=copy(x);restored.source_blob=r.before_blob;
    check(same(restored,base.material_local_instances.find(q=>q.module===owner&&q.line===x.line)),"only material source reference");
  }
  check(rebound===2,"two material source rebindings");
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(out.counts.source_bytes===506715&&d.scope.source_bytes===506715,"exact source total");
  const restoredCounts=copy(out.counts);restoredCounts.source_bytes=base.counts.source_bytes;
  check(same(restoredCounts,base.counts),"only source byte count changed");
  check(d.scope.implementation_origins===45&&d.scope.required_public_declarations===138&&d.scope.required_theorems===118&&d.scope.required_public_definitions===19&&d.scope.required_public_structures===1&&d.scope.printed_material_bodies===34&&d.scope.required_generated_members===20&&d.scope.expected_own_fresh_roots===46,"same45/138/34/20/46");
  for(const x of out.modules)if(x.module!==owner)check(same(x,base.modules.find(y=>y.module===x.module)),"other44 owners exact");
  for(const x of out.required_public_declarations)if(x.module!==owner)check(same(x,base.required_public_declarations.find(y=>y.name===x.name&&y.module===x.module)),"other137 complete public records exact");
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])check(same(out[field],base[field]),"other material arrays exact");
  for(const x of out.material_local_instances)if(x.module!==owner)check(same(x,base.material_local_instances.find(y=>y.module===x.module&&y.line===x.line)),"other local material records exact");
  const protectedKeys=["roots","topological_order","required_public_heads","known_generated_structure_members","existing_boundary_imports","prepared_root_stage","pin_binding","acceptance_gates","controls_unchanged","eighth_failed_execution","eighth_bounded_revision","ninth_failed_execution","ninth_bounded_revision","tenth_failed_execution","tenth_bounded_revision","eleventh_failed_execution","eleventh_bounded_revision","eleventh_consumer_notation_readiness","twelfth_failed_execution","twelfth_bounded_revision","thirteenth_failed_execution","thirteenth_bounded_revision","fourteenth_failed_execution","fourteenth_bounded_revision","fifteenth_failed_execution","fifteenth_bounded_revision"];
  check(same(Object.keys(d.unchanged.protected_sections_sha256),protectedKeys),"all26 protected sections named");
  for(const k of protectedKeys)check(same(out[k],base[k])&&sha256(JSON.stringify(base[k]))===d.unchanged.protected_sections_sha256[k],"protected "+k);
  check(!Object.hasOwn(base,"sixteenth_failed_execution")&&!Object.hasOwn(base,"sixteenth_bounded_revision"),"not already applied");
  check(d.base_source_commit==="d47b621b3c44bebfe301535dc15fbe35fa40357e"&&d.base_source_tree==="6bc77dc57cb049e71ad54654aca792ffa69be6aa","actual failed I15 source");
  out.status="Sixteenth explicit upper-label source-header inference repair; all original mathematical contracts and proof gates remain in force. Actual compiler acceptance is pending.";
  out.base_source_commit=d.base_source_commit;out.base_source_tree=d.base_source_tree;out.sixteenth_failed_execution=d.failed_execution;
  out.sixteenth_bounded_revision={
    schema:d.schema,input_inventory_resolution:d.input_inventory_resolution,bounded_delta_sha256:sha256(deltaText),expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),source_bytes:506715,
    diagnostic_only:false,changed_complete_public_headers:1,unchanged_complete_public_headers:137,unchanged_full_theorem_proof:true,unchanged_full_material_declarations:true,
    source_metadata_rebindings:{public:1,material:2,changed_public_positions:0,changed_material_positions:0,changed_public_headers:1},
    line_rebinding:d.line_rebinding,actual_control_binding:d.actual_control_binding,metadata_method:d.metadata_method,
    note:"Only the bounded delta and pure resolver are published. All prior history, including I15 diagnostic scope, remains exact. The public-header annotation fixes the existing Uret parameter; no map, clock, label, premise or topology is replaced. A separate actual I16 source/control binding and the next real execution are required; no acceptance is claimed."
  };
  check(d.actual_control_binding.activation_authorized_by_this_layer===false&&d.failed_execution.audit_reached===false&&d.failed_execution.strict_invocations===0&&d.failed_execution.compiler_conclusion==="failure","no activation or acceptance");
  const allowedTop=new Set(["status","base_source_commit","base_source_tree","counts","modules","required_public_declarations","material_local_instances"]);
  for(const k of Object.keys(base))if(!allowedTop.has(k))check(same(out[k],base[k]),"other top-level field "+k);
  check(Object.keys(out).length===Object.keys(base).length+2,"only two new provenance fields");
  const reverse=copy(out),rm=reverse.modules.find(x=>x.module===owner),rp=reverse.required_public_declarations.find(x=>x.module===owner);
  for(const k of ["sha","source_sha256","source_bytes","git_blob_computed","git_blob_matches"])rm[k]=copy(old[k]);
  for(const k of ["source_blob","source_header","source_header_sha256"])rp[k]=p0[k];
  for(const x of reverse.material_local_instances)if(x.module===owner)x.source_blob=r.before_blob;
  reverse.counts.source_bytes=base.counts.source_bytes;reverse.status=base.status;reverse.base_source_commit=base.base_source_commit;reverse.base_source_tree=base.base_source_tree;
  delete reverse.sixteenth_failed_execution;delete reverse.sixteenth_bounded_revision;
  check(JSON.stringify(reverse,null,2)+"\n"===inputText,"complete exact inverse and prior history");
  const text=JSON.stringify(out,null,2)+"\n",digest=sha256(text);
  check(digest==="7e4a5ef66a92c7f215bce802d7cd3b9d469348dc502a942c51d2d5da35719f68"&&utf8(text)===606381,"exact output binding");
  return{inventory:out,text,sha256:digest,expanded_inventory_published:false,receipt:{
    schema:"b88d-forest45-sixteenth-bounded-replay-v1",input_effective_sha256:sha256(inputText),delta_blob:"37545b0c19544f03a5c5c989305d73f68b315f6c",delta_sha256:sha256(deltaText),
    effective_inventory_sha256:digest,effective_inventory_utf8_bytes:utf8(text),implementation_source_bytes:506715,changed_source_owners:1,untouched_source_owners:44,
    public_source_rebindings:1,material_source_rebindings:2,changed_complete_public_headers:1,unchanged_complete_public_headers:137,changed_complete_material_bodies:0,changed_source_line_counts:0,changed_public_positions:0,changed_nested_public_positions:0,changed_material_positions:0,
    scope:{owners:45,public:138,material_bodies:34,generated_members:20,fresh_roots:46},exact_full_inverse:true,all26_protected_sections_exact:true,all_imports_and_modes_unchanged:true,
    all_other_top_level_fields_exact:true,all_material_declarations_exact:true,complete_header_annotation_change_honestly_bound:true,
    line_binding_scope:"Physical182/splitLF183 and theorem88 remain exact; local material instances73/76 remain fixed. Only the existing upper-label argument is made explicit; all proof and material text remains exact.",
    historical_controls_and_WB_readiness_preserved:true,separate_actual_control_binding_required:true,graph_recomputed:false,extra_fixtures:false,
    intended_contract_preserved_by_paired_source_reviews:true,no_new_hypothesis_or_instance:true,compiler_acceptance_claimed:false,expanded_inventory_published:false
  }};
}
