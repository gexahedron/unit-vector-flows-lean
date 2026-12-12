// Pure in-memory, source-bound topology readiness resolver. No filesystem or network calls.
(function () {
  "use strict";
  const sha256 = (function () {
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
})();
  const bound = Object.freeze({
    inventory: "5559e0f671ba5509280dfcd394787f1f7e916466",
    delta: "40b8f3cd15ea476c83a1593abb68fd5f3bde0922",
    oldSource: "be1fabb620bbadfdddaeb1dc3e8b7ca7bbca75cd",
    source: "15c0cfb9272815f0a7722491dff6b2923cc5ef5b",
    owner: "JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks",
    changedBody: "JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelContinuationPiece"
  });
  function check(ok, message) { if (!ok) throw new Error(message); }
  function bytes(s) {
    const out=[];
    for (const c of s) {
      const n=c.codePointAt(0);
      if(n<128)out.push(n);
      else if(n<2048)out.push(192|(n>>>6),128|(n&63));
      else if(n<65536)out.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));
      else out.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));
    }
    return Uint8Array.from(out);
  }
  function sha1(b) {
    const n=b.length, data=new Uint8Array(Math.ceil((n+9)/64)*64);
    data.set(b); data[n]=128;
    const end=data.length, hi=Math.floor(n/536870912), lo=(n*8)>>>0;
    for(let i=0;i<4;i++){data[end-8+i]=(hi>>>(24-i*8))&255; data[end-4+i]=(lo>>>(24-i*8))&255;}
    const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0], w=new Uint32Array(80);
    const rot=(x,n)=>(x<<n)|(x>>>(32-n));
    for(let o=0;o<end;o+=64) {
      for(let i=0;i<16;i++){const k=o+4*i;w[i]=((data[k]<<24)|(data[k+1]<<16)|(data[k+2]<<8)|data[k+3])>>>0;}
      for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
      let [a,b0,c,d,e]=H;
      for(let i=0;i<80;i++){
        const f=i<20?((b0&c)|(~b0&d)):i<40?(b0^c^d):i<60?((b0&c)|(b0&d)|(c&d)):(b0^c^d);
        const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
        const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b0,30)>>>0;b0=a;a=t;
      }
      [a,b0,c,d,e].forEach((v,i)=>{H[i]=(H[i]+v)>>>0;});
    }
    return H.map(x=>x.toString(16).padStart(8,"0")).join("");
  }
  function gitBlob(s) { const b=bytes(s), head=bytes("blob "+b.length+"\0"), all=new Uint8Array(head.length+b.length);all.set(head);all.set(b,head.length);return sha1(all); }
  function clone(x){return JSON.parse(JSON.stringify(x));}
  function occurrences(s,x){check(x.length>0,"Empty substitution");return s.split(x).length-1;}
  function rowBody(row){const tail=row.full_source_declaration.slice(row.source_header.length).trimStart();check(tail.startsWith(":="),"Missing exact declaration separator: "+row.name);return tail.slice(2).trim();}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  return function resolveCompactTopologyClock(inventoryText,deltaText,sourceText) {
    check([inventoryText,deltaText,sourceText].every(x=>typeof x==="string"),"Inputs must be exact UTF-8 text strings");
    check(gitBlob(inventoryText)===bound.inventory,"Historical inventory blob mismatch");
    check(gitBlob(deltaText)===bound.delta,"Bounded delta blob mismatch");
    check(gitBlob(sourceText)===bound.source,"Reviewed source blob mismatch");
    const original=JSON.parse(inventoryText),delta=JSON.parse(deltaText),effective=clone(original);
    check(delta.base_inventory_blob===bound.inventory&&delta.old_blob===bound.oldSource&&delta.new_blob===bound.source&&delta.owner===bound.owner,"Delta identities mismatch");
    const indexes=original.owners.map((x,i)=>x.module===bound.owner?i:-1).filter(i=>i>=0);
    check(indexes.length===1,"Exactly one owner required");
    const index=indexes[0],old=original.owners[index],next=effective.owners[index];
    check(old.blob_sha===bound.oldSource&&gitBlob(old.full_source)===bound.oldSource,"Old embedded source mismatch");
    check(old.source_character_count===old.full_source.length,"Old source length mismatch");
    check(sha256(old.full_source)===delta.old_sha256&&sha256(sourceText)===delta.new_sha256,"Source SHA256 mismatch");
    check(delta.exact_substitutions.length===5,"Expected five bounded proof/body regions");
    let replay=old.full_source;
    for(const edit of delta.exact_substitutions){check(occurrences(replay,edit.old)===1,"Nonunique forward substitution");replay=replay.replace(edit.old,edit.next);}
    check(replay===sourceText,"Forward source replay mismatch");
    for(const edit of [...delta.exact_substitutions].reverse()){check(occurrences(replay,edit.next)===1,"Nonunique reverse substitution");replay=replay.replace(edit.next,edit.old);}
    check(replay===old.full_source,"Reverse source replay mismatch");
    next.blob_sha=bound.source; next.full_source=sourceText; next.source_character_count=sourceText.length;
    const decls=[];
    for(const listName of ["public_declarations","private_declarations"]) {
      for(let i=0;i<next[listName].length;i++) {
        const before=old[listName][i],after=next[listName][i];
        check(occurrences(old.full_source,before.full_source_declaration)===1,"Old declaration not unique");
        let full=before.full_source_declaration;
        for(const edit of delta.exact_substitutions) {
          if(full.includes(edit.old)){check(occurrences(full,edit.old)===1,"Declaration substitution not unique");full=full.replace(edit.old,edit.next);}
        }
        check(occurrences(sourceText,full)===1,"New declaration not unique: "+before.name);
        check(full.startsWith(before.source_header),"Public/private header changed: "+before.name);
        after.full_source_declaration=full;
        after.line=sourceText.slice(0,sourceText.indexOf(full)).split("\n").length;
        if(Object.hasOwn(before,"material_definition_body")) after.material_definition_body=rowBody(after);
        if(listName==="private_declarations")check(full===before.full_source_declaration,"Private declaration changed");
        const recorded=delta.declarations.find(x=>x.name===before.name);
        check(recorded&&recorded.old_line===before.line&&recorded.new_line===after.line,"Declaration line binding mismatch");
        check(sha256(before.source_header)===recorded.old_header_sha256&&sha256(after.source_header)===recorded.new_header_sha256,"Header hash mismatch");
        check(sha256(before.full_source_declaration)===recorded.old_declaration_sha256&&sha256(full)===recorded.new_declaration_sha256,"Declaration hash mismatch");
        if(Object.hasOwn(before,"material_definition_body"))check(sha256(before.material_definition_body)===recorded.old_body_sha256&&sha256(after.material_definition_body)===recorded.new_body_sha256,"Material hash mismatch");
        decls.push({name:after.name,kind:after.source_kind,visibility:after.visibility,old_line:before.line,new_line:after.line});
      }
    }
    const changedBodies=[];
    for(let i=0;i<effective.material_body_obligations.length;i++){
      const before=original.material_body_obligations[i],after=effective.material_body_obligations[i];
      if(before.owner!==bound.owner)continue;
      const row=[...next.public_declarations,...next.private_declarations].find(x=>x.name===before.user_name);
      check(row&&Object.hasOwn(row,"material_definition_body"),"Material owner/name mismatch");
      check(before.owner_blob_sha===bound.oldSource&&before.source_header===row.source_header,"Material source/header mismatch");
      after.owner_blob_sha=bound.source;
      after.full_source_declaration=row.full_source_declaration;
      after.material_definition_body=row.material_definition_body;
      if(before.material_definition_body!==after.material_definition_body)changedBodies.push(before.user_name);
    }
    check(same(changedBodies,[bound.changedBody]),"Only the reviewed piece material body may change");
    const restored=clone(effective);restored.owners[index]=clone(old);restored.material_body_obligations=clone(original.material_body_obligations);
    check(same(restored,original),"An unrelated inventory field changed");
    const publicRows=effective.owners.flatMap(x=>x.public_declarations),privateRows=effective.owners.flatMap(x=>x.private_declarations);
    check(effective.owners.length===15&&publicRows.length===45&&privateRows.length===14,"Owner/declaration counts changed");
    check(publicRows.filter(x=>x.source_kind==="theorem").length===39&&publicRows.filter(x=>x.source_kind==="def").length===4&&publicRows.filter(x=>x.source_kind==="abbrev").length===2,"Public kind counts changed");
    check(effective.required_public.length===45&&effective.material_body_obligations.length===7&&effective.private_named_type_obligations.length===14&&effective.generated_state_obligations.length===0,"Audit obligation counts changed");
    check(effective.scope.planned_owned_fresh_sources_with_audit===16,"Fresh-root obligation changed");
    const encoded=JSON.stringify(effective);
    return {
      inventory:effective,
      receipt:{
        schema:"compact-topology-single-owner-resolver-replay-v1",
        status:"source-readiness-only-historical-dependencies-unactivated",
        bindings:bound,old_source_sha256:sha256(old.full_source),new_source_sha256:sha256(sourceText),
        effective_inventory_sha256:sha256(encoded),effective_inventory_utf8_bytes:bytes(encoded).length,
        serialization:"JSON.stringify with preserved parsed insertion order; no trailing newline",
        effective_inventory_published:false,changed_owner_count:1,changed_material_bodies:changedBodies,
        counts:{owners:15,public:45,theorems:39,definitions:4,prop_abbreviations:2,material:7,mandatory_private:14,fresh_roots:16},
        all_other_owner_rows_exact:true,required_public_exact:true,mandatory_private_types_exact:true,all_other_top_level_fields_exact:true,
        dependency_binding_status:"Historical source_baselines/direct_repository_boundaries/direct_external_imports are copied unchanged. They are not a current accepted dependency refresh; later exact bounded refresh is required.",
        review_and_activation_status:"This resolver does not run Lean, grant acceptance, change controls, update refs, or activate the stage.",
        declaration_line_bindings:decls
      }
    };
  };
})()
