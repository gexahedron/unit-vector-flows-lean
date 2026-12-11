function resolveCompactTopologyLevelReadbackNormReadiness(inputText, deltaText, sourceText, sha256, gitBlobSha1) {
  "use strict";
  const check=(ok,message)=>{if(!ok)throw Error(message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const occ=(s,x)=>s.split(x).length-1;
  const utf8=s=>unescape(encodeURIComponent(s)).length;
  const deltaBlob="665cd13839fa313c493c7789a0ade00067bd4627";
  check(typeof inputText==="string"&&typeof deltaText==="string"&&typeof sourceText==="string","exact text inputs");
  check(gitBlobSha1(deltaText)===deltaBlob,"exact bounded delta");
  const d=JSON.parse(deltaText),base=JSON.parse(inputText),out=copy(base);
  check(d.schema==="b88d-compact-topology-level-readback-norm-readiness-delta-v1","schema");
  check(sha256(inputText)===d.input_inventory_sha256&&d.input_inventory_sha256==="61fc8bb2589dab3a38ee10902f27f78be46d5d5b100d8cdbd6120777e8d2022e","exact current 61fc input");
  check(d.owner==="JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback","fixed owner");
  check(d.old_source_blob==="46a50e1c15ca4a20e3529f30b5127a18a5ffe93a"&&d.new_source_blob==="1613d892827f82327967acb92c0c25269307fb57","fixed source pair");
  const index=base.owners.findIndex(o=>o.module===d.owner);
  check(index>=0&&base.owners.filter(o=>o.module===d.owner).length===1,"unique owner");
  const old=base.owners[index],next=out.owners[index];
  check(old.path===d.path&&old.blob_sha===d.old_source_blob&&gitBlobSha1(old.full_source)===d.old_source_blob&&sha256(old.full_source)===d.old_source_sha256,"old embedded source");
  check(gitBlobSha1(sourceText)===d.new_source_blob&&sha256(sourceText)===d.new_source_sha256,"new exact source");
  check(old.source_character_count===old.full_source.length&&old.full_source.length===d.old_source_character_count&&sourceText.length===d.new_source_character_count,"UTF16 source character counts");
  check(utf8(old.full_source)===d.old_source_utf8_bytes&&utf8(sourceText)===d.new_source_utf8_bytes,"UTF8 byte counts");
  check(old.full_source.trimEnd().split("\n").length===d.old_source_lines&&sourceText.trimEnd().split("\n").length===d.new_source_lines&&d.new_source_lines===d.old_source_lines+1,"exact source line counts");
  check(d.exact_changes.length===2,"two proof regions");
  let replay=old.full_source;
  for(const e of d.exact_changes){
    check(occ(replay,e.before)===1&&replay.indexOf(e.before)===e.index,"unique indexed forward region");
    replay=replay.slice(0,e.index)+e.after+replay.slice(e.index+e.before.length);
  }
  check(replay===sourceText,"whole forward source");
  for(const e of [...d.exact_changes].reverse()){
    check(replay.slice(e.index,e.index+e.after.length)===e.after,"indexed inverse region");
    replay=replay.slice(0,e.index)+e.before+replay.slice(e.index+e.after.length);
  }
  check(replay===old.full_source,"whole inverse source");
  next.blob_sha=d.new_source_blob;next.full_source=sourceText;next.source_character_count=sourceText.length;
  const changedProofs=[],positions=[],bindings=new Map(d.declaration_bindings.map(x=>[x.name,x]));
  check(bindings.size===10&&d.declaration_bindings.length===10,"all six public/four private bindings");
  let publicPositions=0,privatePositions=0;
  for(const list of ["public_declarations","private_declarations"]){
    for(let i=0;i<old[list].length;i++){
      const before=old[list][i],after=next[list][i],binding=bindings.get(before.name);
      check(binding&&binding.before===before.line&&binding.kind===before.visibility&&sha256(before.source_header)===binding.header_sha256,"old full header binding");
      check(occ(old.full_source,before.full_source_declaration)===1,"unique old declaration");
      let full=before.full_source_declaration;
      for(const e of d.exact_changes)if(full.includes(e.before)){
        check(occ(full,e.before)===1,"unique declaration proof edit");
        full=full.replace(e.before,e.after);
      }
      check(occ(sourceText,full)===1&&full.startsWith(before.source_header),"whole new declaration and unchanged header");
      after.full_source_declaration=full;
      after.line=sourceText.slice(0,sourceText.indexOf(full)).split("\n").length;
      check(after.line===binding.after,"new line binding");
      if(full!==before.full_source_declaration){
        check(list==="public_declarations"&&before.source_kind==="theorem","only public theorem proofs change");
        changedProofs.push(before.name);
      }
      if(list==="private_declarations")check(full===before.full_source_declaration,"all full private proofs exact");
      check(!Object.hasOwn(before,"material_definition_body"),"changed owner has no material definition");
      if(after.line!==before.line){if(list==="public_declarations")publicPositions++;else privatePositions++;}
      const restored=copy(after);restored.full_source_declaration=before.full_source_declaration;restored.line=before.line;
      check(same(restored,before),"unlisted declaration field changed");
      positions.push({name:after.name,visibility:after.visibility,before:before.line,after:after.line});
    }
  }
  check(same(changedProofs,[
    "JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_other_level_cuts_avoid_bounded_test"
  ]),"exact one changed theorem proof");
  check(publicPositions===4&&privatePositions===1,"exact declaration position changes");
  check(base.material_body_obligations.filter(r=>r.owner===d.owner).length===0,"no material source rebinding");
  const restoredOwner=copy(next);
  for(const k of ["blob_sha","full_source","source_character_count","public_declarations","private_declarations"])restoredOwner[k]=copy(old[k]);
  check(same(restoredOwner,old),"other owner metadata preserved");
  const reverse=copy(out);reverse.owners[index]=copy(old);
  check(JSON.stringify(reverse)===inputText,"complete original inventory inverse before provenance");
  check(out.owners.length===15&&out.required_public.length===45&&out.material_body_obligations.length===7&&out.private_named_type_obligations.length===14&&out.scope.planned_owned_fresh_sources_with_audit===16,"scope preserved");
  check(same(out.owners.filter((_,i)=>i!==index),base.owners.filter((_,i)=>i!==index)),"other fourteen owners exact");
  const protectedKeys=Object.keys(base).filter(k=>k!=="owners");
  check(protectedKeys.length===19&&same(Object.keys(d.unchanged.protected_fields_sha256),protectedKeys),"all nineteen prior non-owner fields");
  for(const key of protectedKeys)check(same(out[key],base[key])&&sha256(JSON.stringify(base[key]))===d.unchanged.protected_fields_sha256[key],"protected field "+key);
  check(utf8(inputText)===d.input_inventory_utf8_bytes&&d.input_inventory_utf8_bytes===358079,"exact input byte count");
  check(!Object.hasOwn(base,"compact_level_readback_norm_readiness"),"layer already applied");
  out.compact_level_readback_norm_readiness={
    status:"uncompiled preventive proof-only candidate; topology remains unactivated",
    input_inventory_sha256:d.input_inventory_sha256,bounded_delta:deltaBlob,
    owner_review:d.owner_review,owner_machine:d.owner_machine,independent_source_review:d.independent_source_review,
    old_source:d.old_source_blob,new_source:d.new_source_blob,changed_proof_names:changedProofs,
    all_headers_private_proofs_and_material_bodies_exact:true,
    forest_dependency_acceptance_added:false,topology_activation:false,
    source_character_count_convention:d.source_character_count_convention,
    actual_moving_diagnostic_packet:d.actual_moving_diagnostic_packet,
    compact_puncture_membership_proof_preserved:true
  };
  const inverse=copy(out);delete inverse.compact_level_readback_norm_readiness;inverse.owners[index]=copy(old);
  check(JSON.stringify(inverse)===inputText,"complete exact inverse including historical fields and key order");
  const text=JSON.stringify(out),digest=sha256(text);
  check(digest==="889d93f1de608ad594663614167b53b38ad9979640f331de1d3c3c9f741ed061"&&utf8(text)===359296,"exact independently assembled output");
  return {inventory:out,text,sha256:digest,receipt:{
    schema:"b88d-topology-level-readback-norm-readiness-replay-v1",result:"PASS for bounded exact source-metadata preparation only",
    input_inventory_sha256:d.input_inventory_sha256,delta:deltaBlob,
    output_inventory_sha256:digest,output_inventory_utf8_bytes:utf8(text),
    serialization:"JSON.stringify with preserved insertion order; no indentation or final LF",
    source_blob:d.new_source_blob,source_utf16_units:sourceText.length,source_utf8_bytes:utf8(sourceText),
    changed_owners:1,unchanged_owners:14,changed_theorem_proofs:1,changed_headers:0,changed_private_proofs:0,
    changed_material_bodies:0,rebound_material_source_rows:0,public_position_changes:4,private_position_changes:1,
    declaration_positions:positions,complete_exact_inventory_inverse:true,
    all_other_inventory_fields_and_prior_history_exact:true,unchanged_non_owner_top_level_fields:19,all_imports_modes_and_dependency_bindings_exact:true,
    scope:d.counts,expanded_inventory_published:false,observed_topology_failure:false,compiler_acceptance:false,topology_activation:false
  }};
}
