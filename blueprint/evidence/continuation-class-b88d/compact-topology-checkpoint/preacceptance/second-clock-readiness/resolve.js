function resolveCompactTopologySecondClockReadiness(inventoryText, deltaText, sourceText, sha256, gitBlobSha1) {
  "use strict";
  const require = (ok, message) => { if (!ok) throw Error(message); };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const occurrences = (s,x) => s.split(x).length-1;
  const deltaBlob = "f4c4295227b9bed5ed6cabc3d3e8a7f64d84f360";
  require(gitBlobSha1(deltaText) === deltaBlob, "Wrong exact bounded delta");
  const delta = JSON.parse(deltaText), original = JSON.parse(inventoryText);
  require(sha256(inventoryText) === delta.input_inventory_sha256, "Wrong exact prior inventory");
  require(delta.input_inventory_sha256 === "e3a2ad8c0d59597c02acced472192eff55ce207f738a86d3c0c03cc0594cf96f", "Wrong geometry-refreshed input");
  require(delta.old_source_blob === "15c0cfb9272815f0a7722491dff6b2923cc5ef5b" &&
    delta.new_source_blob === "8d81087c4ef2505abb70abc35ea08dd4f99393b0", "Wrong source pair");
  require(gitBlobSha1(sourceText) === delta.new_source_blob &&
    sha256(sourceText) === delta.new_source_sha256, "Wrong candidate source");
  const index = original.owners.findIndex(x=>x.module===delta.owner);
  require(index>=0 && original.owners.filter(x=>x.module===delta.owner).length===1, "Wrong owner");
  const old = original.owners[index], effective = JSON.parse(JSON.stringify(original)), next = effective.owners[index];
  require(old.path===delta.path && old.blob_sha===delta.old_source_blob &&
    gitBlobSha1(old.full_source)===delta.old_source_blob &&
    sha256(old.full_source)===delta.old_source_sha256, "Wrong old embedded source");
  require(delta.exact_changes.length===2, "Wrong proof-region count");
  let replay=old.full_source;
  for(const edit of delta.exact_changes) {
    require(occurrences(replay,edit.before)===1 && replay.indexOf(edit.before)===edit.index, "Nonunique forward edit");
    replay=replay.slice(0,edit.index)+edit.after+replay.slice(edit.index+edit.before.length);
  }
  require(replay===sourceText, "Forward replay mismatch");
  for(const edit of [...delta.exact_changes].reverse()) {
    require(replay.slice(edit.index,edit.index+edit.after.length)===edit.after, "Inverse edit mismatch");
    replay=replay.slice(0,edit.index)+edit.before+replay.slice(edit.index+edit.after.length);
  }
  require(replay===old.full_source, "Whole source inverse mismatch");
  next.blob_sha=delta.new_source_blob;
  next.full_source=sourceText;
  next.source_character_count=sourceText.length;
  const changedProofs=[], lines=[];
  for(const list of ["public_declarations","private_declarations"]) {
    for(let i=0;i<old[list].length;i++) {
      const before=old[list][i], after=next[list][i];
      require(occurrences(old.full_source,before.full_source_declaration)===1,"Prior declaration not unique");
      let full=before.full_source_declaration;
      for(const edit of delta.exact_changes) if(full.includes(edit.before)) {
        require(occurrences(full,edit.before)===1,"Declaration edit ambiguous");
        full=full.replace(edit.before,edit.after);
      }
      require(occurrences(sourceText,full)===1 && full.startsWith(before.source_header),"New full declaration/header mismatch");
      after.full_source_declaration=full;
      after.line=sourceText.slice(0,sourceText.indexOf(full)).split("\n").length;
      if(full!==before.full_source_declaration) {
        require(list==="public_declarations" && before.source_kind==="theorem","Only public theorem proofs may change");
        changedProofs.push(before.name);
      }
      if(Object.hasOwn(before,"material_definition_body")) require(full===before.full_source_declaration,"Material body changed");
      lines.push({name:after.name,before:before.line,after:after.line});
    }
  }
  require(same(changedProofs,[
    "JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelCoordinate_data",
    "JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelContinuationPiece_map"
  ]),"Wrong changed proofs");
  let materialRows=0;
  for(const row of effective.material_body_obligations) if(row.owner===delta.owner) {
    require(row.owner_blob_sha===delta.old_source_blob,"Material binding mismatch");
    const decl=[...next.public_declarations,...next.private_declarations].find(x=>x.name===row.user_name);
    require(decl && decl.full_source_declaration===row.full_source_declaration &&
      decl.source_header===row.source_header && decl.material_definition_body===row.material_definition_body,
      "Material declaration changed");
    row.owner_blob_sha=delta.new_source_blob;
    materialRows++;
  }
  require(materialRows===3,"Wrong owner material count");
  const restored=JSON.parse(JSON.stringify(effective));
  restored.owners[index]=old;
  restored.material_body_obligations=original.material_body_obligations;
  require(same(restored,original),"Unrelated inventory field changed");
  require(effective.owners.length===15 && effective.required_public.length===45 &&
    effective.material_body_obligations.length===7 && effective.private_named_type_obligations.length===14 &&
    effective.scope.planned_owned_fresh_sources_with_audit===16,"Scope changed");
  effective.second_clock_readiness={
    status:"uncompiled proof-only candidate; topology remains unactivated",
    input_inventory_sha256:delta.input_inventory_sha256,
    bounded_delta:deltaBlob,
    owner_review:delta.owner_review,
    old_source:delta.old_source_blob,new_source:delta.new_source_blob,
    changed_proof_names:changedProofs,
    all_headers_and_material_bodies_exact:true,
    dependency_acceptance_added:false
  };
  const text=JSON.stringify(effective), hash=sha256(text);
  return {inventory:effective,text,sha256:hash,receipt:{
    schema:"b88d-topology-second-clock-readiness-replay-v1",
    result:"PASS for bounded source replay only",
    delta:deltaBlob,input_inventory_sha256:delta.input_inventory_sha256,
    output_inventory_sha256:hash,output_inventory_utf8_bytes:unescape(encodeURIComponent(text)).length,
    serialization:"JSON.stringify with preserved insertion order; no indentation or final LF",
    changed_owners:1,changed_theorem_proofs:2,changed_headers:0,changed_material_bodies:0,
    rebound_material_source_rows:3,all_other_inventory_fields_exact:true,
    declaration_lines:lines,scope:delta.counts,
    expanded_inventory_published:false,compiler_acceptance:false
  }};
}
