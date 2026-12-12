// Pure bounded dependency-provenance resolver. No files, network, refs or activation.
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
  const apply = function applyTopologyCandidateDependencyDelta(base, delta, sha256) {
  const must=(x,m)=>{if(!x)throw Error(m);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const copy=x=>JSON.parse(JSON.stringify(x));
  must(delta.schema==="compact-topology-candidate-dependency-rebind-v1","Wrong bounded delta schema");
  must(sha256(JSON.stringify(base))===delta.input_effective_inventory_sha256,"Wrong preceding clock-resolved inventory");
  must(base.owners.length===15&&base.required_public.length===45&&base.material_body_obligations.length===7&&base.private_named_type_obligations.length===14&&base.scope.planned_owned_fresh_sources_with_audit===16,"Wrong topology scope");
  for(const [key,hash] of Object.entries(delta.unchanged_sections_sha256))
    must(sha256(JSON.stringify(base[key]))===hash,"Protected input section differs: "+key);
  must(base.direct_repository_boundaries.length===31&&sha256(JSON.stringify(base.direct_repository_boundaries))===delta.input_direct_boundaries_sha256,"Historical direct boundaries differ");
  must(delta.changed_direct_source_rows.length===4&&new Set(delta.changed_direct_source_rows.map(r=>r.module)).size===4,"Expected four unique direct source changes");
  const out=copy(base), refs=delta.direct_reference_policy;
  const gs=new Set(refs.geometry_modules),fs=new Set(refs.forest_modules), names=new Set(base.direct_repository_boundaries.map(r=>r.module));
  must(gs.size===5&&fs.size===8&&[...gs,...fs].every(m=>names.has(m))&&[...gs].every(m=>!fs.has(m)),"Direct provenance partition differs");
  const updates=new Map(delta.changed_direct_source_rows.map(r=>[r.module,r]));
  must([...updates.keys()].every(m=>names.has(m)),"Changed direct module is absent");
  const source=delta.source_baseline_updates;
  out.source_baselines={...out.source_baselines,...source};
  const counts={geometry:0,forest:0,main:0};
  for(const row of out.direct_repository_boundaries){
    const stage=gs.has(row.module)?"geometry":fs.has(row.module)?"forest":"main";
    counts[stage]++;
    const u=updates.get(row.module);
    if(u){
      must(row.path===u.path&&row.blob_sha===u.old_blob&&row.source_character_count===u.old_source_character_count&&stage===u.stage,"Changed direct row does not bind its historical source");
      row.blob_sha=u.new_blob;row.source_character_count=u.new_source_character_count;
    }
    row.source_ref=source[stage+"_source"];
  }
  must(same(counts,refs.expected_counts),"Direct provenance counts differ");
  const cert=out.partition.excluded_parent_certificate;
  must(cert.blob_sha===delta.partition_certificate_update.old_blob,"Historical certificate differs");
  cert.blob_sha=delta.partition_certificate_update.new_blob;
  const candidate=delta.candidate_dependency_binding;
  must(candidate.status==="unaccepted candidate bindings; no activation"&&candidate.compiler_acceptance_claimed===false&&candidate.activation_authorized===false&&candidate.full_inventory_or_graph_published===false,"Acceptance or publication authority cannot be introduced");
  must(candidate.changed_reachable_owned_dependencies.length===13&&candidate.changed_reachable_owned_dependencies.filter(r=>r.stage==="geometry").length===10&&candidate.changed_reachable_owned_dependencies.filter(r=>r.stage==="forest").length===3,"Changed prerequisite scope differs");
  must(candidate.changed_reachable_owned_dependencies.every(r=>r.required_by_current_topology===true&&r.candidate_accepted===false),"Prerequisite acceptance cannot be inferred");
  out.candidate_dependency_binding=copy(candidate);
  out.status=delta.output_status;
  for(const [key,hash] of Object.entries(delta.unchanged_sections_sha256))
    must(sha256(JSON.stringify(out[key]))===hash,"Protected topology section changed: "+key);
  const restored=copy(out);
  restored.status=base.status;restored.source_baselines=copy(base.source_baselines);
  restored.direct_repository_boundaries=copy(base.direct_repository_boundaries);restored.partition=copy(base.partition);
  delete restored.candidate_dependency_binding;
  must(same(restored,base),"Unrelated inventory metadata changed");
  return out;
};
  return function resolveTopologyCandidateDependencies(clockResolvedInventoryText, deltaText) {
    if (typeof clockResolvedInventoryText !== "string" || typeof deltaText !== "string") throw Error("Inputs must be exact text");
    if (sha256(clockResolvedInventoryText) !== "44a9cf51937c4a927bf78ee2cbab1a943e03f65508e7c619cc657401b0db28aa") throw Error("Wrong exact clock-resolved inventory text");
    if (sha256(deltaText) !== "a36f9075ee53379603f67ca02052d4aaaf4a2a86264f242faf899d441222be03") throw Error("Wrong immutable dependency delta text");
    const input=JSON.parse(clockResolvedInventoryText),delta=JSON.parse(deltaText);
    const inventory=apply(input,delta,sha256),encoded=JSON.stringify(inventory);
    const hash=sha256(encoded);
    if (hash !== "5261023e71da6ec7c1345742ba9eda4915ac5061b21a25c6b4ca3f52c6798283" || hash !== delta.output_effective_inventory_sha256) throw Error("Effective dependency inventory digest mismatch");
    let bytes=0;for(const c of encoded){const n=c.codePointAt(0);bytes+=n<128?1:n<2048?2:n<65536?3:4;}
    if (bytes !== delta.output_inventory_utf8_bytes || encoded.length !== delta.output_inventory_character_count) throw Error("Effective inventory size mismatch");
    return {inventory,receipt:{
      schema:"compact-topology-candidate-dependency-replay-v1",
      status:"PASS for provenance replay only; geometry and forest candidates remain unaccepted",
      input_inventory_sha256:delta.input_effective_inventory_sha256,
      historical_inventory:delta.historical_topology_inventory,
      clock_resolver:delta.preceding_clock_resolver,
      dependency_delta_blob:"973ed5fb7965739644334360560af7a8d91191ce",
      dependency_delta_sha256:"a36f9075ee53379603f67ca02052d4aaaf4a2a86264f242faf899d441222be03",
      effective_inventory_sha256:hash,effective_inventory_utf8_bytes:bytes,
      serialization:"JSON.stringify with preserved insertion order; no trailing newline",
      fixed_scope:delta.fixed_scope,own_source_or_contract_changes:0,
      direct_repository_boundaries:31,direct_source_blob_changes:4,
      direct_provenance_counts:delta.direct_reference_policy.expected_counts,
      changed_reachable_owned_dependencies:13,
      changed_dependency_counts:delta.candidate_dependency_binding.changed_reachable_owned_dependency_counts,
      source_baselines:delta.source_baseline_updates,
      graph_summary:delta.candidate_dependency_binding.graph_summary,
      all_protected_sections_exact:true,all_unrelated_fields_exact:true,
      compiler_acceptance_claimed:false,activation_authorized:false,
      expanded_inventory_or_graph_published:false,
      required_next_step:"Obtain actual accepted forest/geometry evidence and rebind exact accepted publication trees before production activation; independently compile/audit the separate topology stage."
    }};
  };
})()
