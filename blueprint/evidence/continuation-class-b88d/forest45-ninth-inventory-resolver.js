function resolveForest45NinthInventory(inputText, deltaText, sha256) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw new Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const utf8=s=>{let n=0;for(const c of s){const p=c.codePointAt(0);n+=p<128?1:p<2048?2:p<65536?3:4;}return n;};
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sha256==="function","exact texts and UTF8 SHA256 required");
  check(sha256(inputText)==="68030200ee4b8999ccfdb06bcfbf3f495387b8e53bff9f2b199e4d473810d4e9","exact I8 input bytes");
  check(sha256(deltaText)==="e71ca84c9084a7bbab02e972ef41096da09e3b17bbe61fc231a55052c2f2d2d7","exact ninth bounded delta bytes");
  const base=JSON.parse(inputText),d=JSON.parse(deltaText),out=JSON.parse(inputText);
  check(d.schema==="b88d-forest45-ninth-bounded-source-revision-v1","schema");
  check(d.input_inventory_resolution.effective_sha256===sha256(inputText),"input linkage");
  check(base.modules.length===45&&base.required_public_declarations.length===138,"base scope");
  check(d.source_replacements.length===2,"two sources only");
  const allowed=["OriginalRootCutLevelWindows","FrozenGraphClassTransport"].map(x=>"JainFirst.Unconditional.ContinuationLevelClass."+x);
  const replacements=new Map(d.source_replacements.map(r=>[r.module,r]));
  check(replacements.size===2&&allowed.every(m=>replacements.has(m)),"two fixed source owners");
  const beforeModules=new Map(base.modules.map(m=>[m.module,m]));
  let publicRebindings=0,materialRebindings=0;
  for(const r of d.source_replacements){
    const old=beforeModules.get(r.module),m=out.modules.find(x=>x.module===r.module);
    check(old&&old.path===r.path&&old.sha===r.before_blob&&old.source_sha256===r.before_source_sha256,"old source identity");
    check(/^[a-f0-9]{40}$/.test(r.after_blob)&&/^[a-f0-9]{64}$/.test(r.source_sha256),"new source hashes");
    check(Number.isSafeInteger(r.source_bytes)&&r.source_bytes>0&&r.lines===old.lines,"source bytes and unchanged line count");
    check(r.reviews.owner&&r.reviews.independent,"paired source reviews");
    const expectedPublic=base.required_public_declarations.filter(p=>p.module===r.module);
    const pb=new Map(r.public_bindings.map(p=>[p.name,p]));
    check(pb.size===r.public_bindings.length&&pb.size===expectedPublic.length,"complete public map");
    for(const p of expectedPublic){
      const b=pb.get(p.name);
      check(b&&b.line===p.line&&b.source_header_sha256===p.source_header_sha256&&sha256(p.source_header)===b.source_header_sha256,"unchanged complete public header and position");
    }
    const expectedMaterial=[...base.material_public_definitions_and_structure,...base.material_private_definitions].filter(p=>p.module===r.module);
    const mb=new Map(r.material_bindings.map(p=>[p.name,p]));
    check(mb.size===r.material_bindings.length&&mb.size===expectedMaterial.length,"complete material map");
    for(const p of expectedMaterial){
      const b=mb.get(p.name||p.logical_source_name);
      check(b&&b.line===p.line&&b.full_source_declaration_sha256===p.full_source_declaration_sha256&&sha256(p.full_source_declaration)===b.full_source_declaration_sha256,"unchanged full material body and position");
    }
    m.sha=r.after_blob;m.source_sha256=r.source_sha256;m.source_bytes=r.source_bytes;m.lines=r.lines;m.git_blob_computed=r.after_blob;m.git_blob_matches=true;
    const restored=copy(m);
    for(const key of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches"])restored[key]=copy(old[key]);
    check(same(restored,old),"unlisted changed-module field");
    for(const p of out.required_public_declarations.filter(p=>p.module===r.module)){
      const before=base.required_public_declarations.find(x=>x.module===r.module&&x.name===p.name);
      check(p.source_blob===r.before_blob,"old public source reference");
      p.source_blob=r.after_blob;publicRebindings++;
      const restoredPublic=copy(p);restoredPublic.source_blob=before.source_blob;
      check(same(restoredPublic,before),"public field other than source identity changed");
    }
    for(const field of ["material_public_definitions_and_structure","material_private_definitions"]){
      for(const p of out[field].filter(p=>p.module===r.module)){
        const name=p.name||p.logical_source_name,before=base[field].find(x=>x.module===r.module&&(x.name||x.logical_source_name)===name);
        check(p.source_blob===r.before_blob,"old material source reference");
        p.source_blob=r.after_blob;materialRebindings++;
        const restoredMaterial=copy(p);restoredMaterial.source_blob=before.source_blob;
        check(same(restoredMaterial,before),"material field other than source identity changed");
      }
    }
  }
  check(publicRebindings===11&&materialRebindings===6,"exact11 public and6 material rebindings");
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(out.counts.source_bytes===504388&&d.scope.source_bytes===504388,"source total");
  check(d.scope.implementation_origins===45&&d.scope.required_public_declarations===138&&d.scope.required_theorems===118&&d.scope.required_public_definitions===19&&d.scope.required_public_structures===1&&d.scope.printed_material_bodies===34&&d.scope.required_generated_members===20&&d.scope.expected_own_fresh_roots===46,"scope unchanged");
  for(const m of out.modules)if(!replacements.has(m.module))check(same(m,beforeModules.get(m.module)),"other43 owners");
  const protectedKeys=["roots","topological_order","required_public_heads","known_generated_structure_members","existing_boundary_imports","prepared_root_stage","pin_binding","material_local_instances","acceptance_gates","controls_unchanged","eighth_failed_execution","eighth_bounded_revision"];
  check(same(Object.keys(d.unchanged.protected_sections_sha256),protectedKeys),"protected field list");
  for(const key of protectedKeys)check(same(out[key],base[key])&&sha256(JSON.stringify(base[key]))===d.unchanged.protected_sections_sha256[key],"protected field "+key);
  check(same(out.required_public_declarations.map(p=>[p.module,p.name,p.kind,p.source_header,p.line]),base.required_public_declarations.map(p=>[p.module,p.name,p.kind,p.source_header,p.line])),"all138 public headers/kinds/order/positions");
  for(const field of ["material_public_definitions_and_structure","material_private_definitions"])check(same(out[field].map(p=>[p.module,p.name||p.logical_source_name,p.full_source_declaration,p.line]),base[field].map(p=>[p.module,p.name||p.logical_source_name,p.full_source_declaration,p.line])),"all material source bodies/positions");
  check(!Object.hasOwn(base,"ninth_failed_execution")&&!Object.hasOwn(base,"ninth_bounded_revision"),"layer already applied");
  out.status="Ninth two-source proof repair candidate; actual source/control binding, fresh execution and independent semantic acceptance remain required.";
  out.base_source_commit=d.base_source_commit;out.base_source_tree=d.base_source_tree;
  out.ninth_failed_execution=d.failed_execution;
  out.ninth_bounded_revision={
    schema:d.schema,input_inventory_resolution:d.input_inventory_resolution,
    bounded_delta_sha256:sha256(deltaText),
    expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),
    source_bytes:504388,unchanged_complete_public_headers:true,unchanged_full_material_declarations:true,
    source_metadata_rebindings:{public:11,material:6},
    actual_control_binding:d.actual_control_binding,
    metadata_method:d.metadata_method,
    note:"Only the bounded implementation delta and pure resolver are published. All prior control/source records remain history. The ninth actual source/control receipt must bind the unchanged audit and the new exact-cache launcher separately."
  };
  check(out.ninth_bounded_revision.actual_control_binding.activation_authorized_by_this_layer===false&&out.ninth_failed_execution.audit_reached===false&&out.ninth_failed_execution.strict_invocations===0,"honest failed execution and no activation");
  const reverse=copy(out);
  for(const r of d.source_replacements){
    const m=reverse.modules.find(x=>x.module===r.module),old=beforeModules.get(r.module);
    for(const key of ["sha","source_sha256","source_bytes","lines","git_blob_computed","git_blob_matches"])m[key]=copy(old[key]);
    for(const p of reverse.required_public_declarations.filter(p=>p.module===r.module))p.source_blob=r.before_blob;
    for(const field of ["material_public_definitions_and_structure","material_private_definitions"])for(const p of reverse[field].filter(p=>p.module===r.module))p.source_blob=r.before_blob;
  }
  reverse.counts.source_bytes=base.counts.source_bytes;reverse.status=base.status;
  reverse.base_source_commit=base.base_source_commit;reverse.base_source_tree=base.base_source_tree;
  delete reverse.ninth_failed_execution;delete reverse.ninth_bounded_revision;
  check(JSON.stringify(reverse,null,2)+"\n"===inputText,"complete exact inverse");
  const text=JSON.stringify(out,null,2)+"\n",digest=sha256(text);
  check(digest==="d76dfb7a175f6028af3466b50617cda18aadb43da70bb22470c20b2341057faa"&&utf8(text)===558636,"exact expected output");
  return {inventory:out,text,sha256:digest,expanded_inventory_published:false,receipt:{
    schema:"b88d-forest45-ninth-bounded-replay-v1",
    input_effective_sha256:"68030200ee4b8999ccfdb06bcfbf3f495387b8e53bff9f2b199e4d473810d4e9",
    delta_blob:"0506239d5a09a2373567a0c5a4e9f220ee170ccb",delta_sha256:sha256(deltaText),
    effective_inventory_sha256:digest,effective_inventory_utf8_bytes:utf8(text),implementation_source_bytes:504388,
    changed_source_owners:2,untouched_source_owners:43,public_source_rebindings:11,material_source_rebindings:6,
    changed_complete_public_headers:0,changed_complete_material_bodies:0,
    scope:{owners:45,public:138,material_bodies:34,generated_members:20,fresh_roots:46},
    exact_full_inverse:true,all_protected_sections_exact:true,all_imports_and_modes_unchanged:true,
    all_source_lines_interpretation:"Unchanged total line counts and declaration positions; the two proof texts do change.",
    unchanged_proof_text:false,
    historical_controls_preserved:true,separate_actual_control_binding_required:true,
    graph_recomputed:false,extra_fixtures:false,compiler_acceptance_claimed:false,expanded_inventory_published:false
  }};
}
