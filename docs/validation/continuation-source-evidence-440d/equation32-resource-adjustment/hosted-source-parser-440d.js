const SOURCE_SCOPE_COUNTS = Object.freeze({equation57:57,coherent12:12});
const SOURCE_ARCHIVE_LIMITS = Object.freeze({equation57:32*1024*1024,coherent12:16*1024*1024});

function sha256Bytes(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.length > 256 * 1024 * 1024) throw new Error("Invalid bounded byte input");
  const K = [0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H = new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]);
  const size = Math.ceil((bytes.length + 9) / 64) * 64;
  const data = new Uint8Array(size); data.set(bytes); data[bytes.length] = 0x80;
  const dv = new DataView(data.buffer);
  dv.setUint32(size - 8, Math.floor(bytes.length / 0x20000000), false);
  dv.setUint32(size - 4, (bytes.length * 8) >>> 0, false);
  const W = new Uint32Array(64), r = (x,n) => (x >>> n) | (x << (32-n));
  for (let offset=0; offset<size; offset+=64) {
    for (let t=0;t<16;t++) W[t] = dv.getUint32(offset + 4*t, false);
    for (let t=16;t<64;t++) {
      const x=W[t-15], y=W[t-2], s0=r(x,7)^r(x,18)^(x>>>3), s1=r(y,17)^r(y,19)^(y>>>10);
      W[t]=(W[t-16]+s0+W[t-7]+s1)>>>0;
    }
    let [a,b,c,d,e,f,g,h]=H;
    for (let t=0;t<64;t++) {
      const s1=r(e,6)^r(e,11)^r(e,25), ch=(e&f)^(~e&g);
      const t1=(h+s1+ch+K[t]+W[t])>>>0, s0=r(a,2)^r(a,13)^r(a,22), maj=(a&b)^(a&c)^(b&c);
      const t2=(s0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
  }
  return Array.from(H,x=>x.toString(16).padStart(8,"0")).join("");
}
function asciiBytes(s) {
  if ([...s].some(c=>c.charCodeAt(0)>127)) throw new Error("Expected ASCII input");
  return Uint8Array.from(s,c=>c.charCodeAt(0));
}

function utf8Bytes(s) {
  if (typeof s!=="string" || s.length>256*1024*1024) throw new Error("Invalid bounded UTF8 string");
  let n=0;
  for(const ch of s) { const c=ch.codePointAt(0);if(c>=0xd800&&c<=0xdfff)throw new Error("Unpaired UTF-16 surrogate");n+=c<0x80?1:c<0x800?2:c<0x10000?3:4; }
  if(n>256*1024*1024)throw new Error("UTF8 byte bound exceeded");
  const out=new Uint8Array(n);let i=0;
  for(const ch of s) {
    const c=ch.codePointAt(0);
    if(c<0x80)out[i++]=c;
    else if(c<0x800){out[i++]=0xc0|(c>>>6);out[i++]=0x80|(c&63);}
    else if(c<0x10000){out[i++]=0xe0|(c>>>12);out[i++]=0x80|((c>>>6)&63);out[i++]=0x80|(c&63);}
    else{out[i++]=0xf0|(c>>>18);out[i++]=0x80|((c>>>12)&63);out[i++]=0x80|((c>>>6)&63);out[i++]=0x80|(c&63);}
  }
  return out;
}

function requireEvidence(ok, message) { if(!ok) throw new Error(message); }
function bytesHex(data) { return Array.from(data,x=>x.toString(16).padStart(2,"0")).join(""); }
function decodeBase64(s,limit=16*1024*1024) {
  requireEvidence(limit===16*1024*1024||limit===32*1024*1024,"Unknown archive byte limit");
  requireEvidence(typeof s==="string"&&s.length<=limit*3/2&&s.length%4===0,"Invalid bounded base64");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const table=new Uint8Array(128);table.fill(255);
  for(let i=0;i<alphabet.length;i++)table[alphabet.charCodeAt(i)]=i;
  const padding=s.endsWith("==")?2:s.endsWith("=")?1:0, bodyEnd=s.length-padding;
  for(let i=0;i<s.length;i++){const c=s.charCodeAt(i);requireEvidence(i<bodyEnd?c<128&&table[c]!==255:c===61,"Invalid base64 alphabet/padding");}
  const n=s.length/4*3-padding;
  requireEvidence(n<=limit,"Decoded archive bound exceeded");
  const out=new Uint8Array(n);let j=0;
  for(let i=0;i<s.length;i+=4) {
    const a=table[s.charCodeAt(i)],b=table[s.charCodeAt(i+1)];
    const c=i+2<bodyEnd?table[s.charCodeAt(i+2)]:0,d=i+3<bodyEnd?table[s.charCodeAt(i+3)]:0,v=(a<<18)|(b<<12)|(c<<6)|d;
    if(j<n)out[j++]=(v>>>16)&255;if(j<n)out[j++]=(v>>>8)&255;if(j<n)out[j++]=v&255;
    if(i+4===s.length)requireEvidence(padding===2?(b&15)===0:padding===1?(c&3)===0:true,"Noncanonical base64 padding");
  }
  return out;
}
function parseHostedEvidenceLogs(logs, expected) {
  requireEvidence(Array.isArray(logs) && logs.length>0 && logs.length<=32,"Expected1to32 job logs");
  requireEvidence(expected&&expected.consumer&&Number.isInteger(expected.receive_job_id),"Expected independently pinned consumer/run binding");
  requireEvidence(typeof expected.scope_preset==="string"&&Object.hasOwn(SOURCE_SCOPE_COUNTS,expected.scope_preset),"Unknown/missing source-only scope preset");
  const count=SOURCE_SCOPE_COUNTS[expected.scope_preset],archiveLimit=SOURCE_ARCHIVE_LIMITS[expected.scope_preset];
  const keys=["GITHUB_REPOSITORY","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_SHA"];
  requireEvidence(Object.keys(expected.consumer).length===4&&keys.every(k=>typeof expected.consumer[k]==="string")&&/^[0-9]+$/.test(expected.consumer.GITHUB_RUN_ID)&&/^[0-9]+$/.test(expected.consumer.GITHUB_RUN_ATTEMPT)&&/^[0-9a-f]{40}$/.test(expected.consumer.GITHUB_SHA),"Invalid expected consumer identity");
  const parts=new Map(),ready=[],jobIds=new Set(); let common=null;
  for(const item of logs) {
    requireEvidence(item && typeof item.content==="string" && item.content.length<=4*1024*1024,"Oversized/missing job log");
    requireEvidence(Number.isInteger(item.job_id)&&!jobIds.has(item.job_id),"Missing/duplicate independently selected job");jobIds.add(item.job_id);
    let begin=null,end=null,inside=false,body=[];
    for(let line of item.content.split("\n")) {
      if(line.endsWith("\r"))line=line.slice(0,-1);
      line=line.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,"");
      if(line.startsWith("JAIN440D_TRANSPORT_READY ")) {
        requireEvidence(!inside,"Ready marker inside payload");ready.push({job_id:item.job_id,value:JSON.parse(line.slice("JAIN440D_TRANSPORT_READY ".length))});
      } else if(line.startsWith("JAIN440D_EXPORT_BEGIN ")) {
        requireEvidence(!begin&&!end&&!inside,"Duplicate start frame");
        begin=JSON.parse(line.slice("JAIN440D_EXPORT_BEGIN ".length));inside=true;
      } else if(line.startsWith("JAIN440D_EXPORT_END ")) {
        requireEvidence(inside&&begin&&!end,"Unexpected end frame");
        end=JSON.parse(line.slice("JAIN440D_EXPORT_END ".length));inside=false;
      } else if(inside) {
        requireEvidence(line.startsWith("JAIN440D_")&&!line.includes("\r"),"Unexpected data inside frame");
        body.push(line+"\n");
      }
    }
    requireEvidence(begin&&end&&!inside&&JSON.stringify(begin)===JSON.stringify(end),"Incomplete/changed export frame");
    const {part,...c}=begin;
    requireEvidence(part&&Number.isInteger(part.index)&&part.index>=0&&part.index<c.part_count&&c.part_count<=32,"Invalid part index");
    requireEvidence(part.path==="part-"+String(part.index).padStart(3,"0")+".txt"&&!parts.has(part.index),"Duplicate/foreign part");
    const text=body.join("");const bytes=utf8Bytes(text);
    requireEvidence(bytes.length===part.bytes&&body.length===part.lines&&part.weighted_log_bytes===bytes.length+64*body.length&&part.weighted_log_bytes<=2490000,"Part size/line/weight mismatch");
    requireEvidence(sha256Bytes(bytes)===part.sha256,"Part digest mismatch");
    requireEvidence(common===null||JSON.stringify(common)===JSON.stringify(c),"Different payload/consumer frames");
    common=c;parts.set(part.index,{text,job_id:item.job_id,descriptor:part});
  }
  requireEvidence(parts.size===common.part_count,"Missing transport part");
  requireEvidence(common.scope_preset===expected.scope_preset,"Transport scope differs from independently pinned preset");
  requireEvidence(common.consumer&&Object.keys(common.consumer).length===4&&keys.every(k=>common.consumer[k]===expected.consumer[k]),"Consumer differs from independently pinned run/integration");
  requireEvidence(parts.get(0)?.job_id===expected.receive_job_id&&ready.length===1&&ready[0].job_id===expected.receive_job_id,"Part0/ready marker is not from the pinned receiving job");
  const anchor=ready[0].value;
  requireEvidence(["archive_bytes","archive_sha256","payload_bytes","payload_sha256","part_count"].every(k=>anchor[k]===common[k])&&anchor.scope_preset===common.scope_preset&&anchor.actual_gate_roots===count&&anchor.owned_roots===count,"Receiving-job transport anchor differs");
  const ordered=Array.from({length:common.part_count},(_,i)=>{requireEvidence(parts.has(i),"Missing part sequence");return parts.get(i);});
  const raw=ordered.map(x=>x.text).join(""); const rawBytes=utf8Bytes(raw);
  requireEvidence(rawBytes.length===common.payload_bytes&&sha256Bytes(rawBytes)===common.payload_sha256,"Complete payload digest mismatch");
  const files=Object.create(null);let stage="payload",current=null,archiveInfo=null,b64=[],b64Count=0;
  const infoEqual=(a,b)=>a.archive_bytes===b.archive_bytes&&a.archive_sha256===b.archive_sha256;
  const safePath=s=>typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!s.includes("\\")&&!/[\u0000-\u001f\u007f]/.test(s)&&s.split("/").every(x=>x!==""&&x!=="."&&x!=="..");
  for(const line of raw.slice(0,-1).split("\n")) {
    const sep=line.indexOf(" ");requireEvidence(sep>0,"Missing record separator");
    const kind=line.slice(0,sep),data=line.slice(sep+1);
    if(kind==="JAIN440D_PAYLOAD") {
      const v=JSON.parse(data);requireEvidence(stage==="payload"&&v.schema==="jain-440d-lossless-log-payload/v1"&&infoEqual(v,common),"Wrong payload start");stage="texts";
    } else if(kind==="JAIN440D_TEXT_BEGIN") {
      const v=JSON.parse(data);
      requireEvidence(stage==="texts"&&!current&&safePath(v.path)&&!Object.hasOwn(files,v.path)&&Number.isInteger(v.bytes)&&v.bytes>=0&&v.bytes<=64*1024*1024&&/^[0-9a-f]{64}$/.test(v.sha256),"Invalid/duplicate text file");
      current={info:v,chunks:[],count:0};
    } else if(kind==="JAIN440D_TEXT") {
      requireEvidence(stage==="texts"&&current,"Text outside file");
      const p=data.indexOf(" "),index=Number(data.slice(0,p)),v=JSON.parse(data.slice(p+1));
      requireEvidence(p>0&&Number.isInteger(index)&&index===current.count&&typeof v==="string","Text segment sequence differs");
      current.chunks.push(v);current.count++;
    } else if(kind==="JAIN440D_TEXT_END") {
      requireEvidence(stage==="texts"&&current,"Unexpected text end");
      const v=JSON.parse(data),{segments,...info}=v;
      requireEvidence(JSON.stringify(info)===JSON.stringify(current.info)&&segments===current.count,"Text ending differs");
      const text=current.chunks.join(""),bytes=utf8Bytes(text);
      requireEvidence(bytes.length===info.bytes&&sha256Bytes(bytes)===info.sha256,"Original text bytes differ");
      files[info.path]={text,bytes:info.bytes,sha256:info.sha256};current=null;
    } else if(kind==="JAIN440D_ARCHIVE_BEGIN") {
      const v=JSON.parse(data);requireEvidence(stage==="texts"&&!current&&v.encoding==="base64"&&v.line_characters===1024&&infoEqual(v,common),"Invalid archive beginning");
      archiveInfo=v;stage="archive";
    } else if(kind==="JAIN440D_B64") {
      requireEvidence(stage==="archive","Archive segment outside archive");
      const p=data.indexOf(" "),index=Number(data.slice(0,p)),v=data.slice(p+1);
      requireEvidence(p>0&&index===b64Count&&v.length>0&&v.length<=1024&&/^[A-Za-z0-9+/]+={0,2}$/.test(v),"Archive segment sequence/encoding differs");
      b64.push(v);b64Count++;
    } else if(kind==="JAIN440D_ARCHIVE_END") {
      const v=JSON.parse(data);requireEvidence(stage==="archive"&&v.segments===b64Count&&infoEqual(v,archiveInfo),"Archive ending differs");stage="complete";
    } else throw new Error("Unexpected transport record: "+kind);
  }
  requireEvidence(stage==="complete"&&!current,"Incomplete transport payload");
  const base64=b64.join(""),bytes=decodeBase64(base64,archiveLimit);
  requireEvidence(bytes.length===common.archive_bytes&&bytes.length<=archiveLimit&&sha256Bytes(bytes)===common.archive_sha256,"Owned archive digest/size mismatch");
  return {schema:"jain-440d-cloud-received-log-transport/v1",transport_verification:"all-parts-full-text-and-archive-digests-verified",proof_acceptance:"independent-review-required",scope_preset:common.scope_preset,consumer:common.consumer,
    archive_bytes:bytes.length,archive_sha256:common.archive_sha256,archive_base64:base64,payload_sha256:common.payload_sha256,payload_bytes:common.payload_bytes,
    parts:ordered.map(x=>({job_id:x.job_id,...x.descriptor})),files};
}


function selftestSourcePreset(scope_preset) {
  const count=SOURCE_SCOPE_COUNTS[scope_preset];
  const compact=v=>JSON.stringify(v,Object.keys(v).sort()).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const jsonString=v=>JSON.stringify(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const original='∀ α → β 😀\r\nquotes" slash\\\t\n';
  const info={path:"runs/1/logs/Audit.log",bytes:utf8Bytes(original).length,sha256:sha256Bytes(utf8Bytes(original))};
  const archive=utf8Bytes("transport-only fixture");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  let b64="";for(let i=0;i<archive.length;i+=3){const a=archive[i],b=archive[i+1]||0,c=archive[i+2]||0,v=(a<<16)|(b<<8)|c;b64+=alphabet[(v>>>18)&63]+alphabet[(v>>>12)&63]+(i+1<archive.length?alphabet[(v>>>6)&63]:"=")+(i+2<archive.length?alphabet[v&63]:"=");}
  const ainfo={archive_bytes:archive.length,archive_sha256:sha256Bytes(archive)};
  const lines=[
    "JAIN440D_PAYLOAD "+compact({schema:"jain-440d-lossless-log-payload/v1",...ainfo}),
    "JAIN440D_TEXT_BEGIN "+compact(info),
    "JAIN440D_TEXT 0 "+jsonString(original.slice(0,5)),
    "JAIN440D_TEXT 1 "+jsonString(original.slice(5)),
    "JAIN440D_TEXT_END "+compact({...info,segments:2}),
    "JAIN440D_ARCHIVE_BEGIN "+compact({...ainfo,encoding:"base64",line_characters:1024}),
    "JAIN440D_B64 0 "+b64,
    "JAIN440D_ARCHIVE_END "+compact({...ainfo,segments:1})];
  const payload=lines.join("\n")+"\n";
  const consumer={GITHUB_REPOSITORY:"gexahedron/unit-vector-flows-lean",GITHUB_RUN_ID:"123",GITHUB_RUN_ATTEMPT:"1",GITHUB_SHA:"0".repeat(40)};
  const expected={consumer,receive_job_id:1000,scope_preset};
  const common={scope_preset,consumer,...ainfo,payload_bytes:utf8Bytes(payload).length,payload_sha256:sha256Bytes(utf8Bytes(payload)),part_count:2};
  const groups=[lines.slice(0,3),lines.slice(3)];
  const logs=groups.map((rows,index)=>{
    const text=rows.join("\n")+"\n", bytes=utf8Bytes(text);
    const part={index,path:"part-"+String(index).padStart(3,"0")+".txt",bytes:bytes.length,lines:rows.length,weighted_log_bytes:bytes.length+64*rows.length,sha256:sha256Bytes(bytes)};
    const frame=JSON.stringify({...common,part});
    const ready={...ainfo,payload_bytes:common.payload_bytes,payload_sha256:common.payload_sha256,part_count:2,scope_preset,actual_gate_roots:count,owned_roots:count};
    const log=["ordinary log",...(index===0?["JAIN440D_TRANSPORT_READY "+JSON.stringify(ready)]:[]),"JAIN440D_EXPORT_BEGIN "+frame,...rows,"JAIN440D_EXPORT_END "+frame,"post job"];
    return {job_id:1000+index,content:log.map(s=>"2026-12-10T00:00:00.1234567Z "+s).join("\r\n")+"\r\n"};
  });
  const result=parseHostedEvidenceLogs(logs,expected);
  requireEvidence(result.files[info.path].text===original && result.archive_base64===b64&&result.parts.length===2,"Complete fixture roundtrip failed");
  const negative=[
    logs.slice(0,1),
    [{...logs[0],content:logs[0].content.replace('"actual_gate_roots":'+count,'"actual_gate_roots":110')},logs[1]],
    [{...logs[0],content:logs[0].content.replace('"owned_roots":'+count,'"owned_roots":9')},logs[1]],
    [logs[0],logs[0]],
    [logs[0],{...logs[1],content:logs[1].content.replace("JAIN440D_TEXT 1","JAIN440D_TEXT 9")}],
    [logs[0],{...logs[1],content:logs[1].content.replace("JAIN440D_EXPORT_END ","JAIN440D_MISSING_END ")}],
    [logs[0],{...logs[1],content:logs[1].content.replace(b64,b64.slice(0,-4)+"AAAA")}]
  ];
  for(const bad of negative) { let rejected=false;try{parseHostedEvidenceLogs(bad,expected);}catch{rejected=true;} requireEvidence(rejected,"Malformed/missing/tampered fixture accepted"); }
  for(const badExpected of [{...expected,receive_job_id:999},{...expected,consumer:{...consumer,GITHUB_RUN_ID:"124"}},{...expected,scope_preset:"native110"},{...expected,scope_preset:scope_preset==="equation57"?"coherent12":"equation57"},{...expected,scope_preset:undefined}]){let rejected=false;try{parseHostedEvidenceLogs(logs,badExpected);}catch{rejected=true;}requireEvidence(rejected,"Foreign consumer/receiving job accepted");}
  requireEvidence(bytesHex(decodeBase64("AAEC/w=="))==="000102ff","Base64 vector mismatch");
  for(const bad of ["A===","AB==","AAB=","AAEC/w","AAEC_w=="]){let rejected=false;try{decodeBase64(bad);}catch{rejected=true;}requireEvidence(rejected,"Malformed base64 accepted");}
  requireEvidence(sha256Bytes(utf8Bytes(""))==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","SHA empty vector mismatch");
  requireEvidence(sha256Bytes(utf8Bytes("abc"))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","SHA abc vector mismatch");
  requireEvidence(sha256Bytes(utf8Bytes("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"))==="248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1","SHA multiblock vector mismatch");
  requireEvidence(bytesHex(utf8Bytes("∀α→β😀"))==="e28880ceb1e28692ceb2f09f9880","UTF8 vector mismatch");
  return {scope_preset,complete_unicode_text_and_binary_fixture:"passed",split_parts:2,malformed_transport_cases:7,foreign_consumer_or_scope_cases:5,malformed_base64_cases:5,sha256_standard_vectors:3,utf8_vector:"passed",actual_producer_evidence:"not-received"};
}
function selftestHostedEvidenceParser() { return Object.keys(SOURCE_SCOPE_COUNTS).map(selftestSourcePreset); }
if (typeof module !== "undefined" && module.exports) module.exports={parseHostedEvidenceLogs,selftestHostedEvidenceParser};
if (typeof process !== "undefined" && process.argv.includes("--selftest")) console.log(JSON.stringify(selftestHostedEvidenceParser()));
