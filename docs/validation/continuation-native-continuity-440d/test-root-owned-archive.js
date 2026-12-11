/* Pure-V8 tests for root-owned-archive.js; the fixture is synthetic, never producer evidence. */
function testRootOwnedArchive(verifierSource,vendorSource,fixtureSource) {
  "use strict";
  const api=new Function(verifierSource+"\nreturn NativeOwnedArchive;")();
  const assert=(ok,message)=>{if(!ok)throw new Error("TEST: "+message);};
  assert(api.sha256Bytes(api.utf8Bytes(verifierSource))==="8896137a42adbc50663bdd15b89451ab1ec186e9e855f3308c8b220b614e439c","verifier pin differs");
  assert(api.sha256Bytes(api.utf8Bytes(fixtureSource))==="d7e32e2e6df2223c7fcab883c4cf4721e37c3a477b886bcd193e201d5d144889","fixture pin differs");
  const verify=api.makeVerifier(vendorSource),box={exports:{}},pako=new Function("module","exports",vendorSource+"\nreturn module.exports;")(box,box.exports);
  const fixture=JSON.parse(fixtureSource),archive=api.decodeBase64(fixture.transport.archive_base64);
  assert(archive.length===105009&&api.sha256Bytes(archive)==="582e6c5e7d5376a8d346c6171e5be09306d2d12b450b2834f956f0b59f056e84","synthetic archive binding differs");
  // Only this fixed SHA-bound synthetic fixture is materialized for mutation tests.
  const chunks=[];let total=0;const inflate=new pako.Inflate({windowBits:31,chunkSize:65536});
  inflate.onData=chunk=>{total+=chunk.length;assert(total<=563200,"fixed fixture expansion bound");chunks.push(chunk.slice());};
  assert(inflate.push(archive,true)&&inflate.ended&&inflate.err===0&&total===563200,"synthetic fixture decompression failed");
  const tar=new Uint8Array(total);let at=0;for(const chunk of chunks){tar.set(chunk,at);at+=chunk.length;}
  assert(api.sha256Bytes(tar)==="3a29919aab3843237098c8fa05056d201f6d18499555c2892a081f34612e6184","synthetic tar binding differs");
  const field=(bytes,start,length)=>{let out="";for(let i=start;i<start+length&&bytes[i];i++)out+=String.fromCharCode(bytes[i]);return out;};
  const members=new Map(),headers=[];let pos=0,pending=null;
  while(pos+512<=tar.length){const header=tar.subarray(pos,pos+512);if(header.every(x=>x===0))break;
    const name=field(header,0,100),size=parseInt(field(header,124,12),8),type=String.fromCharCode(header[156]),body=tar.subarray(pos+512,pos+512+size);
    headers.push({offset:pos,name,size,type,bodyOffset:pos+512});
    if(type==="x"){const match=/^[0-9]+ path=([^\n]+)\n$/.exec(api.decodeUtf8(body));assert(match,"trusted fixture PAX differs");pending={path:match[1],offset:pos};}
    else{assert(type==="0","trusted fixture type differs");const path=pending?pending.path:name;members.set(path,{body,header:pos,pax:pending?.offset??null});pending=null;}
    pos+=512+Math.ceil(size/512)*512;
  }
  assert(members.size===74&&headers.filter(x=>x.type==="x").length===39,"trusted fixture inventory differs");
  const files=Object.create(null);
  for(const [path,entry]of members)if(path!=="checkpoint.json"&&path!=="checkpoint.sha256"&&!path.includes("/strict/"))files[path]={text:api.decodeUtf8(entry.body),bytes:entry.body.length,sha256:api.sha256Bytes(entry.body)};
  assert(Object.keys(files).length===18,"fixture text selection differs");
  const recovered={...fixture.transport,files},expected={...fixture.expected,pins_json:files["expected-pins.json"].text};
  const checks=[],passed=(name,details={})=>checks.push({name,status:"passed",...details});
  const reject=(name,fn,needle)=>{let message=null;try{fn();}catch(e){message=String(e.message||e);}assert(message!==null&&(!needle||message.includes(needle)),name+" did not reject at expected check: "+message);passed(name,{observed_rejection:message});};
  const b64=bytes=>{const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let rows=[],row="";for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=bytes[i+1]||0,c=bytes[i+2]||0,v=(a<<16)|(b<<8)|c;row+=alphabet[(v>>>18)&63]+alphabet[(v>>>12)&63]+(i+1<bytes.length?alphabet[(v>>>6)&63]:"=")+(i+2<bytes.length?alphabet[v&63]:"=");if(row.length>=8192){rows.push(row);row="";}}rows.push(row);return rows.join("");};
  const withArchive=bytes=>({...recovered,archive_bytes:bytes.length,archive_sha256:api.sha256Bytes(bytes),archive_base64:b64(bytes)});
  const join=(a,b)=>{const out=new Uint8Array(a.length+b.length);out.set(a);out.set(b,a.length);return out;};
  const gzip=bytes=>pako.gzip(bytes,{level:9,header:{time:0,os:255}});
  const tarBad=(name,mutate,needle)=>{const changed=tar.slice();const output=mutate(changed)||changed;reject(name,()=>verify(withArchive(gzip(output)),expected),needle);};
  const checksum=(bytes,offset)=>{bytes.fill(32,offset+148,offset+156);let sum=0;for(let i=offset;i<offset+512;i++)sum+=bytes[i];const value=sum.toString(8).padStart(6,"0")+"\0 ";for(let i=0;i<8;i++)bytes[offset+148+i]=value.charCodeAt(i);};
  const putField=(bytes,offset,length,text)=>{assert(text.length<=length,"test field overflow");bytes.fill(0,offset,offset+length);for(let i=0;i<text.length;i++)bytes[offset+i]=text.charCodeAt(i);};
  const putOctal=(bytes,offset,length,value)=>putField(bytes,offset,length,value.toString(8).padStart(length-1,"0")+"\0");
  const textChanged=(path,value)=>{const text=JSON.stringify(value,null,2)+"\n";return{...recovered,files:{...files,[path]:{text,bytes:api.utf8Bytes(text).length,sha256:api.sha256Bytes(api.utf8Bytes(text))}}};};
  const result=verify(recovered,expected);
  assert(result.archive_base64===recovered.archive_base64&&result.archive_sha256===recovered.archive_sha256&&result.archive_bytes===105009,"original compressed archive not preserved");
  assert(result.regular_members===74&&result.pax_headers===39&&result.tar_bytes===563200&&Object.keys(result.original_texts).length===20&&result.metadata.strict_results.records.length===110,"actual helper archive coverage differs");
  assert(result.original_texts["checkpoint.json"].sha256===api.sha256Bytes(members.get("checkpoint.json").body),"checkpoint exposure differs");
  passed("actual_unchanged_python_helper_archive",{regular_members:74,pax_headers:39,tar_bytes:563200,original_text_files:20,compiler_records:110,owned_logs:9,owned_facets:54,archive_preserved:true});
  reject("modified_vendor",()=>api.makeVerifier(vendorSource+"\n"),"pinned pako");
  reject("independent_consumer",()=>verify(recovered,{...expected,consumer:{...expected.consumer,GITHUB_RUN_ID:"124"}}),"consumer binding");
  reject("independent_receiving_job",()=>verify(recovered,{...expected,receive_job_id:1001}),"receiving job");
  reject("independent_pin_bytes",()=>verify(recovered,{...expected,pins_json:expected.pins_json+"\n"}),"pinned input bytes");
  const changedArchive=archive.slice();changedArchive[20]^=1;
  reject("outer_compressed_digest",()=>verify({...recovered,archive_base64:b64(changedArchive)},expected),"compressed archive hash");
  reject("invalid_base64",()=>verify({...recovered,archive_base64:recovered.archive_base64.slice(0,-1)+"_"},expected),"base64");
  for(const [name,index]of [["gzip_crc_corruption",archive.length-8],["gzip_isize_corruption",archive.length-4]]){const changed=archive.slice();changed[index]^=1;reject(name,()=>verify(withArchive(changed),expected),"gzip stream");}
  reject("gzip_truncation",()=>verify(withArchive(archive.subarray(0,-1)),expected),"gzip stream");
  const empty=gzip(new Uint8Array(0));
  reject("gzip_empty_member_before",()=>verify(withArchive(join(empty,archive)),expected),"gzip stream");
  reject("gzip_empty_member_after",()=>verify(withArchive(join(archive,empty)),expected),"gzip stream");
  reject("gzip_two_tar_members",()=>verify(withArchive(join(archive,archive)),expected),"tar expansion bound");
  reject("gzip_trailing_non_gzip",()=>verify(withArchive(join(archive,new Uint8Array([1,2,3,4]))),expected),"gzip stream");
  reject("gzip_trailing_zero",()=>verify(withArchive(join(archive,new Uint8Array([0]))),expected),"gzip stream");
  const gzipHeader=archive.slice();gzipHeader[3]=8;reject("gzip_unsupported_header_flags",()=>verify(withArchive(gzipHeader),expected),"gzip header");
  const first=headers.find(h=>h.type==="0"),second=headers.filter(h=>h.type==="0")[1],pax=headers.find(h=>h.type==="x"),afterPax=headers.find(h=>h.offset>pax.offset&&h.type==="0");
  tarBad("tar_checksum",bytes=>{bytes[first.offset]^=1;},"tar checksum");
  tarBad("unsafe_tar_path",bytes=>{putField(bytes,first.offset,100,"../escape");checksum(bytes,first.offset);},"unsafe/noncanonical");
  tarBad("duplicate_tar_member",bytes=>{putField(bytes,second.offset,100,first.name);checksum(bytes,second.offset);},"foreign/duplicate");
  tarBad("tar_symlink",bytes=>{bytes[first.offset+156]=50;checksum(bytes,first.offset);},"link/nonregular");
  tarBad("tar_global_pax",bytes=>{bytes[first.offset+156]=103;checksum(bytes,first.offset);},"link/nonregular");
  tarBad("tar_gnu_longname",bytes=>{bytes[first.offset+156]=76;checksum(bytes,first.offset);},"link/nonregular");
  tarBad("tar_prefix_override",bytes=>{bytes[first.offset+345]=120;checksum(bytes,first.offset);},"prefix extension");
  tarBad("pax_header_path_rewrite",bytes=>{bytes[afterPax.offset]=90;checksum(bytes,afterPax.offset);},"PAX path rewrites");
  tarBad("pax_size_override",bytes=>{const body=field(bytes,pax.bodyOffset,pax.size),i=body.indexOf("path=");assert(i>=0,"test PAX position");putField(bytes,pax.bodyOffset+i,5,"size=");},"unsupported/multiple PAX");
  tarBad("pax_duplicate_records",bytes=>{assert(pax.size*2<=512,"test PAX block bound");const body=bytes.slice(pax.bodyOffset,pax.bodyOffset+pax.size);bytes.set(body,pax.bodyOffset+pax.size);putOctal(bytes,pax.offset+124,12,pax.size*2);checksum(bytes,pax.offset);},"unsupported/multiple PAX");
  tarBad("pax_orphan",bytes=>{bytes.fill(0,afterPax.offset,afterPax.offset+512);},"orphan PAX");
  tarBad("tar_base256_size",bytes=>{bytes[first.offset+124]=128;checksum(bytes,first.offset);},"numeric field");
  tarBad("tar_manifest_size_mismatch",bytes=>{putOctal(bytes,first.offset+124,12,first.size+1);checksum(bytes,first.offset);},"member size");
  const facet=[...members].find(([path])=>path.includes("/strict/"));
  tarBad("binary_facet_body_hash",bytes=>{bytes[facet[1].header+512]^=255;},"body SHA-256");
  const padded=headers.find(h=>h.type==="0"&&h.size%512!==0);
  tarBad("tar_nonzero_body_padding",bytes=>{bytes[padded.bodyOffset+padded.size]=1;},"body padding");
  tarBad("tar_nonzero_trailer",bytes=>{bytes[bytes.length-1]=1;},"trailing tar data");
  tarBad("tar_truncated_padding",bytes=>bytes.subarray(0,-512),"tar ending");
  const last=[...members.values()].at(-1);
  tarBad("missing_last_tar_member",bytes=>{bytes.fill(0,last.pax??last.header);},"incomplete tar inventory");
  reject("streaming_expansion_limit",()=>verify(withArchive(gzip(join(tar,new Uint8Array(4*1024*1024)))),expected),"tar expansion bound");
  const manifest=JSON.parse(files["consumer-manifest.json"].text);manifest.files["checkpoint.json"].sha256="0".repeat(64);
  reject("manifest_receiver_hash_join",()=>verify(textChanged("consumer-manifest.json",manifest),expected),"manifest/receiver file row");
  const report=JSON.parse(files["receiver-report.json"].text);report.reported_complete_fresh_pass=false;
  reject("progress_report_not_final",()=>verify(textChanged("receiver-report.json",report),expected),"final receiver report");
  const vectors=[["","e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"],["abc","ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"],["abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq","248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"]];
  for(const [text,sha]of vectors)assert(api.sha256Bytes(api.utf8Bytes(text))===sha,"SHA standard vector");
  passed("sha256_standard_vectors",{vectors:3});
  const binary=Uint8Array.from({length:120007},(_,i)=>(i*37+11)&255);
  for(const size of [1,7,63,64,65,1023]){const sha=new api.SHA256();for(let i=0;i<binary.length;i+=size)sha.update(binary.subarray(i,i+size));assert(sha.hex()==="c6f05996546777e518d2d4f86aa5ff342327b108e44b05f54e9beb3644017910","chunked SHA boundary");}
  passed("streaming_sha256_binary_boundaries",{bytes:120007,chunk_sizes:[1,7,63,64,65,1023]});
  const json=String.raw`{"safe":9007199254740991,"boundary":9007199254740992,"adjacent":9007199254740993,"max":18446744073709551615,"negative":-18446744073709551615,"zero":-0,"nested":[0,1.0,1e3],"quoted":"18446744073709551615","escaped":"\u0039007199254740993","type":"∀ n : Nat, f 18446744073709551615 n"}`;
  const parsed=api.parseLosslessJson(json);
  assert(parsed.original_text===json&&parsed.value.max==="18446744073709551615"&&parsed.value.boundary!==parsed.value.adjacent&&parsed.value.negative==="-18446744073709551615"&&parsed.value.zero==="-0","lossless integer value");
  assert(parsed.number_tokens.length===9&&parsed.number_tokens.every(t=>Array.isArray(t.path))&&!parsed.number_tokens.some(t=>["quoted","escaped","type"].includes(t.path[0])),"numeric token/string provenance");
  assert(parsed.number_tokens.find(t=>t.path[0]==="max").integer===true&&parsed.number_tokens.find(t=>t.path[0]==="nested"&&t.path[1]===1).integer===false,"integer/fraction token distinction");
  passed("lossless_integer_tokens",{numeric_tokens:9,adjacent_safe_unsafe:true,max_uint64:true,negative_and_negative_zero:true,quoted_and_escaped_digits_untouched:true,array_paths:true,original_text_preserved:true});
  const invalidJSON=['{"x":01}','{"x":1.}','{"x":+1}','{"x":1e}','{"x":NaN}','{"x":Infinity}','{"x":1,"x":2}','{"x":1,"\\u0078":2}','{"x":"\\ud800"}','[1,]','['.repeat(66)+'0'+']'.repeat(66),'1'.repeat(1025)];
  for(let i=0;i<invalidJSON.length;i++)reject("lossless_json_reject_"+i,()=>api.parseLosslessJson(invalidJSON[i]),"OwnedArchive:");
  const text="∀ α → β 😀\r\n";assert(api.decodeUtf8(api.utf8Bytes(text))===text,"UTF8 exact roundtrip");
  for(const [i,data]of [[192,175],[237,160,128],[240,159,152],[244,144,128,128]].entries())reject("utf8_reject_"+i,()=>api.decodeUtf8(new Uint8Array(data)),"UTF-8");
  passed("utf8_exact_roundtrip");
  return{schema:"jain-440d-root-archive-offline-tests/v1",status:"passed",runtime:"functions.exec pure V8",actual_producer_evidence:"not-received",verifier_sha256:api.sha256Bytes(api.utf8Bytes(verifierSource)),vendor_sha256:api.vendor_sha256,fixture_sha256:api.sha256Bytes(api.utf8Bytes(fixtureSource)),original_synthetic_archive_sha256:fixture.transport.archive_sha256,tests:checks,test_count:checks.length};
}
