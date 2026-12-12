function resolveForest45SeventhInventory(baseText, deltaText, sha256) {
  const check=(ok,message)=>{if(!ok)throw new Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const base=JSON.parse(baseText),d=JSON.parse(deltaText);
  check(d.schema==="b88d-forest45-seventh-bounded-source-revision-v1","delta schema");
  check(d.base_inventory_blob==="9dcccb279cdf39fa85686fa994d6ef41d3067e3c","historical base");
  check(sha256(baseText)===d.base_inventory_sha256,"exact base bytes");
  check(base.modules.length===45 && base.required_public_declarations.length===138,"base scope");
  check(d.source_replacements.length===4 && d.changed_public_headers.length===9 && d.changed_material_declarations.length===4,"bounded delta cardinality");
  const allowed=["OriginalMatchedLevelClocks","FrozenGraphClassTransport","CoefficientCollarClassTransport","OriginalCoefficientCutStateGeometry"].map(x=>"JainFirst.Unconditional.ContinuationLevelClass."+x);
  const byModule=new Map(d.source_replacements.map(r=>[r.module,r]));
  check(byModule.size===4 && allowed.every(m=>byModule.has(m)),"four fixed owners");
  const out=JSON.parse(baseText),beforeModules=new Map(base.modules.map(m=>[m.module,m]));
  const publicUpdates=new Map(),materialUpdates=new Map();
  for(const u of d.changed_public_headers){
    const k=u.module+"::"+u.name;check(!publicUpdates.has(k)&&byModule.has(u.module),"unique affected public header");
    const old=base.required_public_declarations.find(r=>r.module===u.module&&r.name===u.name);
    check(old && old.source_header_sha256===u.before_sha256 && sha256(old.source_header)===u.before_sha256,"old public header identity");
    check(sha256(u.source_header)===u.source_header_sha256 && u.source_header!==old.source_header,"new complete public header digest");
    publicUpdates.set(k,u);
  }
  for(const u of d.changed_material_declarations){
    const k=u.module+"::"+u.name;check(!materialUpdates.has(k)&&byModule.has(u.module),"unique affected public material");
    const old=base.material_public_definitions_and_structure.find(r=>r.module===u.module&&r.name===u.name);
    check(old && old.full_source_declaration_sha256===u.before_sha256 && sha256(old.full_source_declaration)===u.before_sha256,"old public material identity");
    check(sha256(u.full_source_declaration)===u.full_source_declaration_sha256 && u.full_source_declaration!==old.full_source_declaration,"new full public material digest");
    materialUpdates.set(k,u);
  }
  for(const r of d.source_replacements){
    const old=beforeModules.get(r.module),m=out.modules.find(x=>x.module===r.module);
    check(old && old.path===r.path && old.sha===r.before_blob,"module base binding");
    check(/^[a-f0-9]{40}$/.test(r.after_blob)&&/^[a-f0-9]{64}$/.test(r.source_sha256),"source hash syntax");
    check(Number.isSafeInteger(r.source_bytes)&&r.source_bytes>0&&Number.isSafeInteger(r.lines)&&r.lines>0,"source metrics");
    const pl=new Map(r.public_line_bindings.map(x=>[x.name,x.line]));
    const ml=new Map(r.material_line_bindings.map(x=>[x.name,x.line]));
    const oldPublic=base.required_public_declarations.filter(x=>x.module===r.module);
    const oldMaterial=[...base.material_public_definitions_and_structure,...base.material_private_definitions].filter(x=>x.module===r.module);
    check(pl.size===r.public_line_bindings.length&&pl.size===oldPublic.length&&oldPublic.every(x=>pl.has(x.name)),"complete affected public line mapping");
    check(ml.size===r.material_line_bindings.length&&ml.size===oldMaterial.length&&oldMaterial.every(x=>ml.has(x.name||x.logical_source_name)),"complete affected material line mapping");
    check([...pl.values(),...ml.values()].every(x=>Number.isSafeInteger(x)&&x>0&&x<=r.lines),"line range");
    m.sha=r.after_blob;m.lines=r.lines;m.source_bytes=r.source_bytes;m.source_sha256=r.source_sha256;m.git_blob_computed=r.after_blob;m.git_blob_matches=true;
    for(const p of m.publicDeclarations){check(pl.has(p.name),"public declaration mapped");p.line=pl.get(p.name);}
    for(const p of out.required_public_declarations.filter(x=>x.module===r.module)){
      check(p.source_blob===r.before_blob,"public source identity");
      p.source_blob=r.after_blob;p.line=pl.get(p.name);
      const u=publicUpdates.get(r.module+"::"+p.name);
      if(u){p.source_header=u.source_header;p.source_header_sha256=u.source_header_sha256;}
    }
    for(const p of [...out.material_public_definitions_and_structure,...out.material_private_definitions].filter(x=>x.module===r.module)){
      check(p.source_blob===r.before_blob,"material source identity");
      p.source_blob=r.after_blob;p.line=ml.get(p.name||p.logical_source_name);
      const u=materialUpdates.get(r.module+"::"+(p.name||p.logical_source_name));
      if(u){p.full_source_declaration=u.full_source_declaration;p.full_source_declaration_sha256=u.full_source_declaration_sha256;}
    }
  }
  out.counts.source_bytes=out.modules.reduce((n,m)=>n+m.source_bytes,0);
  check(out.counts.source_bytes===d.scope.source_bytes&&out.counts.source_bytes===503183,"exact total source bytes");
  check(d.scope.implementation_origins===45&&d.scope.required_public_declarations===138&&d.scope.required_theorems===118&&d.scope.required_public_definitions===19&&d.scope.required_public_structures===1&&d.scope.printed_material_bodies===34&&d.scope.required_generated_members===20&&d.scope.expected_own_fresh_roots===46,"unchanged expected scope");
  for(const m of out.modules)if(!byModule.has(m.module))check(same(m,beforeModules.get(m.module)),"untouched source record changed");
  for(const key of ["roots","topological_order","required_public_heads","known_generated_structure_members","existing_boundary_imports","prepared_root_stage","pin_binding","material_local_instances"])check(same(out[key],base[key]),"unchanged inventory boundary "+key);
  check(same(out.required_public_declarations.map(x=>[x.module,x.name,x.kind]),base.required_public_declarations.map(x=>[x.module,x.name,x.kind])),"required public identities");
  check(same(out.material_private_definitions.map(x=>[x.module,x.logical_source_name,x.kind,x.full_source_declaration]),base.material_private_definitions.map(x=>[x.module,x.logical_source_name,x.kind,x.full_source_declaration])),"all private material bodies preserved");
  out.status="Seventh four-source compiler repair candidate; fresh execution and independent semantic acceptance pending.";
  out.prior_inventory_blob=d.base_inventory_blob;
  out.base_source_commit=d.base_source_commit;
  out.base_source_tree=d.base_source_tree;
  out.seventh_failed_execution=d.failed_execution;
  out.seventh_bounded_revision={
    schema:d.schema,base_inventory_blob:d.base_inventory_blob,base_inventory_sha256:d.base_inventory_sha256,
    bounded_delta_sha256:sha256(deltaText),expanded_inventory_published:false,
    source_replacements:d.source_replacements.map(r=>({module:r.module,before_blob:r.before_blob,after_blob:r.after_blob,reviews:r.reviews})),
    changed_public_header_names:d.changed_public_headers.map(x=>x.name),
    changed_public_material_names:d.changed_material_declarations.map(x=>x.name),
    source_bytes:d.scope.source_bytes,
    note:"Only the bounded delta and resolver are published; this complete inventory is reconstructed in memory for the unchanged validators."
  };
  const text=JSON.stringify(out,null,2)+"\n";
  return {inventory:out,text,sha256:sha256(text),expanded_inventory_published:false};
}
