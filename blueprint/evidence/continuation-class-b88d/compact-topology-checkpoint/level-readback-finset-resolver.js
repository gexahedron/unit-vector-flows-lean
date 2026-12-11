function resolveCompactTopologyLevelReadbackFinsetReadiness(inputText, deltaText, sourceText, sha256, gitBlobSha1) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const occ=(s,x)=>s.split(x).length-1;
  const utf8=s=>unescape(encodeURIComponent(s)).length;
  const deltaBlob="990d18318bc7edcdcc6661bfb0a56e9a34bf56a6";
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sourceText==="string","exact text inputs");
  check(gitBlobSha1(deltaText)===deltaBlob,"exact bounded delta");
  const d=JSON.parse(deltaText),base=JSON.parse(inputText),out=copy(base);
  check(d.schema==="b88d-compact-topology-level-readback-finset-readiness-delta-v1","schema");
  check(sha256(inputText)===d.input_inventory_sha256&&d.input_inventory_sha256==="889d93f1de608ad594663614167b53b38ad9979640f331de1d3c3c9f741ed061","exact current 889d input");
  check(utf8(inputText)===d.input_inventory_utf8_bytes&&d.input_inventory_utf8_bytes===359296,"exact input byte count");
  check(d.owner==="JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback","fixed owner");
  check(d.old_source_blob==="1613d892827f82327967acb92c0c25269307fb57"&&d.new_source_blob==="13a1cb9c98dd7141aaef9fa794bea090f86e052f","fixed source pair");
  const index=base.owners.findIndex(o=>o.module===d.owner);
  check(index>=0&&base.owners.filter(o=>o.module===d.owner).length===1,"unique owner");
  const old=base.owners[index],next=out.owners[index],e=d.exact_change;
  check(old.path===d.path&&old.blob_sha===d.old_source_blob&&gitBlobSha1(old.full_source)===d.old_source_blob&&sha256(old.full_source)===d.old_source_sha256,"old embedded source");
  check(gitBlobSha1(sourceText)===d.new_source_blob&&sha256(sourceText)===d.new_source_sha256,"new exact source");
  check(old.source_character_count===old.full_source.length&&old.full_source.length===d.old_source_character_count&&sourceText.length===d.new_source_character_count,"UTF16 source character counts");
  check(utf8(old.full_source)===d.old_source_utf8_bytes&&utf8(sourceText)===d.new_source_utf8_bytes&&d.new_source_utf8_bytes===d.old_source_utf8_bytes+15,"UTF8 source byte counts");
  check(old.full_source.trimEnd().split("\n").length===d.old_source_lines&&sourceText.trimEnd().split("\n").length===d.new_source_lines&&d.new_source_lines===d.old_source_lines&&d.new_source_lines===304,"exact unchanged source line count");
  check(occ(old.full_source,e.before)===1&&old.full_source.indexOf(e.before)===e.index&&old.full_source.slice(0,e.index).split("\n").length===e.source_line&&e.source_line===221,"unique indexed old proof expression");
  check(occ(sourceText,e.after)===1&&sourceText.indexOf(e.after)===e.index,"unique indexed new proof expression");
  check(old.full_source.replace(e.before,e.after)===sourceText&&sourceText.replace(e.after,e.before)===old.full_source,"whole forward and inverse source equality");
  next.blob_sha=d.new_source_blob;next.full_source=sourceText;next.source_character_count=sourceText.length;
  const bindings=new Map(d.declaration_bindings.map(x=>[x.name,x]));
  check(bindings.size===10&&d.declaration_bindings.length===10&&old.public_declarations.length===6&&old.private_declarations.length===4,"all six public and four private bindings");
  const changedProofs=[];
  for(const list of ["public_declarations","private_declarations"]){
    for(let i=0;i<old[list].length;i++){
      const before=old[list][i],after=next[list][i],binding=bindings.get(before.name);
      check(binding&&binding.line===before.line&&binding.visibility===before.visibility&&sha256(before.source_header)===binding.header_sha256&&sha256(before.full_source_declaration)===binding.full_declaration_sha256,"old complete declaration binding");
      check(occ(old.full_source,before.full_source_declaration)===1,"unique old full declaration");
      let full=before.full_source_declaration;
      if(full.includes(e.before)){
        check(list==="public_declarations"&&before.source_kind==="theorem"&&before.name===e.theorem&&occ(full,e.before)===1,"only specified public theorem proof changes");
        full=full.replace(e.before,e.after);
        changedProofs.push(before.name);
      }
      check(occ(sourceText,full)===1&&full.startsWith(before.source_header),"new full declaration and exact header");
      check(sourceText.slice(0,sourceText.indexOf(full)).split("\n").length===before.line,"unchanged declaration position");
      after.full_source_declaration=full;
      if(list==="private_declarations")check(full===before.full_source_declaration,"private proof exact");
      check(!Object.hasOwn(before,"material_definition_body"),"owner has no material definition");
      const restored=copy(after);restored.full_source_declaration=before.full_source_declaration;
      check(same(restored,before),"other declaration fields exact");
    }
  }
  check(same(changedProofs,["JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_root_cuts_avoid_compact_test"]),"exact one changed proof record");
  check(base.material_body_obligations.filter(r=>r.owner===d.owner).length===0,"no material source rebinding");
  const restoredOwner=copy(next);
  for(const k of ["blob_sha","full_source","source_character_count","public_declarations"])restoredOwner[k]=copy(old[k]);
  check(same(restoredOwner,old),"other owner metadata exact");
  const beforeHistory=copy(out);beforeHistory.owners[index]=copy(old);
  check(JSON.stringify(beforeHistory)===inputText,"complete original inventory inverse before history");
  check(out.owners.length===15&&out.required_public.length===45&&out.material_body_obligations.length===7&&out.private_named_type_obligations.length===14&&out.scope.planned_owned_fresh_sources_with_audit===16,"scope unchanged");
  check(same(out.owners.filter((_,i)=>i!==index),base.owners.filter((_,i)=>i!==index)),"other fourteen owners exact");
  const protectedKeys=Object.keys(base).filter(k=>k!=="owners");
  check(protectedKeys.length===20&&same(Object.keys(d.unchanged.protected_fields_sha256),protectedKeys),"all twenty prior non-owner fields");
  for(const key of protectedKeys)check(same(out[key],base[key])&&sha256(JSON.stringify(base[key]))===d.unchanged.protected_fields_sha256[key],"protected field "+key);
  check(!Object.hasOwn(base,"compact_level_readback_finset_readiness"),"readiness layer already applied");
  out.compact_level_readback_finset_readiness={
    status:"uncompiled preventive one-expression proof candidate; topology remains unactivated",
    input_inventory_sha256:d.input_inventory_sha256,bounded_delta:deltaBlob,
    owner_review:d.owner_review,owner_machine:d.owner_machine,
    old_source:d.old_source_blob,new_source:d.new_source_blob,changed_proof_name:d.exact_change.theorem,
    all_headers_positions_private_proofs_and_material_bodies_exact:true,
    forest_dependency_acceptance_added:false,topology_activation:false,
    source_character_count_convention:d.source_character_count_convention,
    actual_moving_diagnostic_packet:d.actual_moving_diagnostic_packet,
    literal_compact_puncture_representation_preserved:true
  };
  const inverse=copy(out);delete inverse.compact_level_readback_finset_readiness;inverse.owners[index]=copy(old);
  check(JSON.stringify(inverse)===inputText,"complete exact inventory inverse with historical fields and key order");
  const text=JSON.stringify(out),digest=sha256(text);
  check(digest==="21b50ebdeb3f763c6679b2ca265c5be2f815f51511a26f4b97f1e488e0f7bbe8"&&utf8(text)===360356,"exact independently assembled output");
  return {inventory:out,text,sha256:digest,receipt:{
    schema:"b88d-compact-topology-level-readback-finset-readiness-replay-v1",
    result:"PASS for bounded unactivated source-metadata readiness only",
    input_inventory_sha256:d.input_inventory_sha256,delta:deltaBlob,
    output_inventory_sha256:digest,output_inventory_utf8_bytes:utf8(text),
    serialization:"JSON.stringify with preserved insertion order; no indentation or final LF",
    source_blob:d.new_source_blob,source_utf16_units:sourceText.length,source_utf8_bytes:utf8(sourceText),
    changed_owners:1,unchanged_owners:14,changed_theorem_proofs:1,changed_headers:0,changed_private_proofs:0,
    changed_material_bodies:0,rebound_material_source_rows:0,public_position_changes:0,private_position_changes:0,
    complete_exact_inventory_inverse:true,all_other_inventory_fields_and_prior_history_exact:true,
    unchanged_non_owner_top_level_fields:20,all_imports_modes_and_dependency_bindings_exact:true,
    scope:d.counts,expanded_inventory_published:false,observed_topology_failure:false,compiler_acceptance:false,topology_activation:false
  }};
}
