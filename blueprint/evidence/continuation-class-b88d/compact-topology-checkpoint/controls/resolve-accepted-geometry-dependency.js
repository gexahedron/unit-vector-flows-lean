// Pure bounded accepted-geometry dependency refresh. No I/O, network, refs or activation.
(function () {
  "use strict";
  const sha256 = (
// UTF-8 SHA256 helper; validated against empty/abc vectors and the complete accepted710 raw log.
(function () {
  const utf8Bytes = function utf8Bytes(s){let n=0;for(const ch of s){const c=ch.codePointAt(0);n+=c<0x80?1:c<0x800?2:c<0x10000?3:4;}const b=new Uint8Array(n);let i=0;for(const ch of s){const c=ch.codePointAt(0);if(c<0x80)b[i++]=c;else if(c<0x800){b[i++]=0xc0|(c>>>6);b[i++]=0x80|(c&63);}else if(c<0x10000){b[i++]=0xe0|(c>>>12);b[i++]=0x80|((c>>>6)&63);b[i++]=0x80|(c&63);}else{b[i++]=0xf0|(c>>>18);b[i++]=0x80|((c>>>12)&63);b[i++]=0x80|((c>>>6)&63);b[i++]=0x80|(c&63);}}return b;};
  const sha256BytesHex = function sha256BytesHex(bytes) {
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const n=bytes.length,len=Math.ceil((n+9)/64)*64,b=new Uint8Array(len); b.set(bytes); b[n]=0x80;
  const bitHi=Math.floor(n*8/4294967296),bitLo=(n*8)>>>0;
  for(let i=0;i<4;i++){b[len-8+i]=(bitHi>>>(24-8*i))&255;b[len-4+i]=(bitLo>>>(24-8*i))&255;}
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],W=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<len;off+=64){
    for(let i=0;i<16;i++){const j=off+4*i;W[i]=((b[j]<<24)|(b[j+1]<<16)|(b[j+2]<<8)|b[j+3])>>>0;}
    for(let i=16;i<64;i++){const s0=ror(W[i-15],7)^ror(W[i-15],18)^(W[i-15]>>>3),s1=ror(W[i-2],17)^ror(W[i-2],19)^(W[i-2]>>>10);W[i]=(W[i-16]+s0+W[i-7]+s1)>>>0;}
    let [a,b0,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const S1=ror(e,6)^ror(e,11)^ror(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+W[i])>>>0;
      const S0=ror(a,2)^ror(a,13)^ror(a,22),maj=(a&b0)^(a&c)^(b0&c),t2=(S0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b0;b0=a;a=(t1+t2)>>>0;
    }
    const v=[a,b0,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
};
  return function sha256Utf8(text) { return sha256BytesHex(utf8Bytes(text)); };
})()
  );
  const utf8 = s => { let n=0; for (const ch of s) { const c=ch.codePointAt(0); n += c<128?1:c<2048?2:c<65536?3:4; } return n; };
  const copy = value => JSON.parse(JSON.stringify(value));
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const need = (condition,message) => { if (!condition) throw new Error(message); };
  const protectedKeys = ["scope","owners","required_public","material_body_obligations","private_named_type_obligations","generated_state_obligations","direct_external_imports","runtime_acceptance_requirements","semantic_scope"];
  const geometryBaselineKeys = ["geometry_source","geometry_tree","geometry_inventory_delta","geometry_inventory_resolver","geometry_effective_inventory_sha256","geometry_acceptance_status","geometry_inventory_layers","geometry_acceptance_receipt","geometry_resolved_binding_receipt"];
  const oldSource = "035be677e113bfc8c5a4f16e5f58c9438787feaa";
  const acceptedSource = "fe59918d3a4805eccba235f39e45abbe04c4febf";
  return function resolveCompactTopologyAcceptedGeometry(inputText,deltaText) {
    need(typeof inputText === "string" && typeof deltaText === "string", "Exact JSON texts required");
    need(sha256(inputText) === "5261023e71da6ec7c1345742ba9eda4915ac5061b21a25c6b4ca3f52c6798283", "Wrong preceding effective inventory");
    need(sha256(deltaText) === "8b519b1609ee542b666be915005a4fc116c5eff54736c4a1fa8236c5ebcde6ba", "Wrong bounded layer");
    const before=JSON.parse(inputText), d=JSON.parse(deltaText), out=copy(before);
    need(d.schema === "b88d-compact-topology-accepted-geometry-dependency-layer-v1", "Wrong schema");
    need(sha256(inputText) === d.input_effective_inventory_sha256 && utf8(inputText) === d.input_effective_inventory_utf8_bytes, "Input metrics mismatch");
    need(same(before.scope,d.fixed_scope), "Scope changed");
    need(before.scope.owners===15 && before.scope.required_public_heads===45 && before.scope.total_material_bodies===7 && before.scope.private_named_declarations===14 && before.scope.planned_owned_fresh_sources_with_audit===16, "Unexpected topology scope");
    need(same(Object.keys(d.unchanged_sections_sha256),protectedKeys), "Protected field list changed");
    for (const key of protectedKeys) need(sha256(JSON.stringify(before[key]))===d.unchanged_sections_sha256[key], "Protected input mismatch: "+key);
    need(sha256(JSON.stringify(before.candidate_dependency_binding))===d.input_historical_candidate_binding_sha256, "Historical binding mismatch");
    need(sha256(JSON.stringify(before.direct_repository_boundaries))===d.input_direct_boundaries_sha256, "Direct input mismatch");
    need(same(Object.keys(d.source_baseline_updates),geometryBaselineKeys), "Unlisted baseline field");
    need(before.source_baselines.geometry_source===oldSource && d.source_baseline_updates.geometry_source===acceptedSource, "Wrong geometry sources");
    need(before.source_baselines.forest_source==="a3492f0be0d14dac68662aea4504881d12eef43b", "Wrong forest candidate");
    need(d.source_baseline_updates.geometry_acceptance_receipt==="743a3fc65392d298d9bbc7a1402b4d6915989f2c" && d.source_baseline_updates.geometry_resolved_binding_receipt==="3afc38c9c1d2bb7c053479d1019965ef91134242", "Wrong acceptance evidence");
    need(d.source_baseline_updates.geometry_effective_inventory_sha256==="525281317dc8b6a406505152ab2c8d4bc60c5268463e86bf869de4aadfd3b871", "Wrong accepted geometry inventory");
    Object.assign(out.source_baselines,d.source_baseline_updates);
    need(d.direct_geometry_row_updates.length===5 && before.direct_repository_boundaries.length===31, "Wrong direct row count");
    const changedModules=new Set();
    let sourceChanges=0;
    for (const update of d.direct_geometry_row_updates) {
      need(!changedModules.has(update.module), "Duplicate direct module");
      changedModules.add(update.module);
      const index=out.direct_repository_boundaries.findIndex(row=>row.module===update.module);
      need(index>=0 && same(out.direct_repository_boundaries[index],update.before), "Direct old row mismatch");
      need(update.before.source_ref===oldSource && update.after.source_ref===acceptedSource, "Wrong direct reference");
      need(update.before.module===update.after.module && update.before.path===update.after.path, "Direct identity changed");
      need(same(Object.keys(update.before),Object.keys(update.after)), "Direct shape changed");
      if (update.before.blob_sha!==update.after.blob_sha) sourceChanges++;
      else need(update.before.source_character_count===update.after.source_character_count, "Unchanged direct source metric changed");
      out.direct_repository_boundaries[index]=copy(update.after);
    }
    need(sourceChanges===2, "Wrong direct source change count");
    need(same(Object.keys(d.partition_updates),["excluded_parent_certificate","geometry_and_forest_are_prerequisites"]), "Unlisted partition field");
    need(d.partition_updates.excluded_parent_certificate.module===before.partition.excluded_parent_certificate.module, "Certificate identity changed");
    need(d.partition_updates.excluded_parent_certificate.blob_sha==="bde6faa225dce3fcef67d0ce5a16b45c68352f23", "Wrong accepted certificate");
    Object.assign(out.partition,d.partition_updates);
    out.status=d.output_status;
    need(!Object.prototype.hasOwnProperty.call(before,"geometry_dependency_refresh"), "Refresh already present");
    out.geometry_dependency_refresh=copy(d.geometry_dependency_refresh);
    const refresh=out.geometry_dependency_refresh;
    need(refresh.changed_reachable_geometry_sources.length===10, "Wrong reachable source change count");
    need(refresh.changed_reachable_geometry_sources.filter(row=>row.direct_topology_import).length===2, "Wrong direct change classification");
    need(refresh.geometry_import_arrays.owners===35 && refresh.geometry_import_arrays.all_unchanged===true, "Import closure changed");
    need(refresh.geometry_contracts.public===46 && refresh.geometry_contracts.material===2 && refresh.geometry_contracts.authored_private_types===1 && refresh.geometry_contracts.all_source_records_unchanged===true, "Geometry contracts changed");
    need(refresh.forest.acceptance_status===before.source_baselines.forest_acceptance_status && refresh.forest.source===before.source_baselines.forest_source, "Forest acceptance changed");
    need(refresh.topology.activation_authorized===false && refresh.topology.compiler_acceptance_claimed===false && refresh.full_conservation_action_status==="open", "Activation or full acceptance claimed");
    for (const key of protectedKeys) need(same(before[key],out[key]), "Protected output changed: "+key);
    need(same(before.candidate_dependency_binding,out.candidate_dependency_binding), "Historical record changed");
    for (const key of Object.keys(before.source_baselines).filter(key=>!key.startsWith("geometry_")))
      need(same(before.source_baselines[key],out.source_baselines[key]), "Non-geometry baseline changed: "+key);
    const unchangedRows=rows=>rows.filter(row=>!changedModules.has(row.module));
    need(same(unchangedRows(before.direct_repository_boundaries),unchangedRows(out.direct_repository_boundaries)), "Forest/main direct row changed");
    const reverse=copy(out);
    for (const key of geometryBaselineKeys) {
      if (Object.prototype.hasOwnProperty.call(before.source_baselines,key)) reverse.source_baselines[key]=copy(before.source_baselines[key]);
      else delete reverse.source_baselines[key];
    }
    for (const update of d.direct_geometry_row_updates) {
      const index=reverse.direct_repository_boundaries.findIndex(row=>row.module===update.module);
      reverse.direct_repository_boundaries[index]=copy(update.before);
    }
    for (const key of Object.keys(d.partition_updates)) reverse.partition[key]=copy(before.partition[key]);
    reverse.status=before.status;
    delete reverse.geometry_dependency_refresh;
    need(JSON.stringify(reverse)===inputText, "Whole inventory inverse mismatch");
    const text=JSON.stringify(out), digest=sha256(text), bytes=utf8(text);
    need(digest===d.output_effective_inventory_sha256 && digest==="e3a2ad8c0d59597c02acced472192eff55ce207f738a86d3c0c03cc0594cf96f", "Output digest mismatch");
    need(bytes===d.output_inventory_utf8_bytes && text.length===d.output_inventory_character_count, "Output size mismatch");
    return {inventory:out,receipt:{
      schema:"b88d-compact-topology-accepted-geometry-replay-v1",
      input_inventory_sha256:d.input_effective_inventory_sha256,
      bounded_delta_blob:"20aee13c430919661725ab6104741eced7791ca2",
      bounded_delta_sha256:"8b519b1609ee542b666be915005a4fc116c5eff54736c4a1fa8236c5ebcde6ba",
      effective_inventory_sha256:digest,effective_inventory_utf8_bytes:bytes,
      serialization:d.output_serialization,
      geometry_source:acceptedSource,geometry_inventory_sha256:d.source_baseline_updates.geometry_effective_inventory_sha256,
      geometry_acceptance_receipt:d.source_baseline_updates.geometry_acceptance_receipt,
      geometry_merged_publication_identity:"pending",
      changed_reachable_geometry_sources:10,direct_geometry_refs:5,direct_source_blobs_changed:2,
      unchanged_direct_forest_rows:8,unchanged_direct_main_rows:18,
      scope:{owners:15,public:45,material:7,named_private:14,fresh_roots:16},
      all_nine_protected_sections_exact:true,historical_candidate_record_exact:true,
      forest_source:before.source_baselines.forest_source,forest_status:before.source_baselines.forest_acceptance_status,
      unrelated_fields_and_whole_inverse_exact:true,
      import_graph_recomputed:false,fixtures_run:false,activation_authorized:false,
      full_conservation_action_status:"open",expanded_inventory_or_graph_published:false
    }};
  };
})()
