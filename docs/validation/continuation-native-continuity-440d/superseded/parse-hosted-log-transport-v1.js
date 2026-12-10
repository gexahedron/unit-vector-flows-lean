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
  const out=[];
  for (const ch of s) {
    const c=ch.codePointAt(0);
    if(c>=0xd800 && c<=0xdfff) throw new Error("Unpaired UTF-16 surrogate");
    if(c<0x80)out.push(c);
    else if(c<0x800)out.push(0xc0|(c>>>6),0x80|(c&63));
    else if(c<0x10000)out.push(0xe0|(c>>>12),0x80|((c>>>6)&63),0x80|(c&63));
    else out.push(0xf0|(c>>>18),0x80|((c>>>12)&63),0x80|((c>>>6)&63),0x80|(c&63));
  }
  return new Uint8Array(out);
}

function requireEvidence(ok, message) { if(!ok) throw new Error(message); }
function bytesHex(data) { return Array.from(data,x=>x.toString(16).padStart(2,"0")).join(""); }
function decodeBase64(s) {
  requireEvidence(typeof s==="string" && s.length<=24*1024*1024 && s.length%4===0 && /^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s), "Invalid bounded base64");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const n=s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0);
  const out=new Uint8Array(n); let j=0;
  for(let i=0;i<s.length;i+=4) {
    const a=alphabet.indexOf(s[i]), b=alphabet.indexOf(s[i+1]);
    const c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]), d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);
    const v=(a<<18)|(b<<12)|(c<<6)|d;
    if(j<n)out[j++]=(v>>>16)&255;if(j<n)out[j++]=(v>>>8)&255;if(j<n)out[j++]=v&255;
    if(i+4===s.length)requireEvidence(s.endsWith("==")?(b&15)===0:s.endsWith("=")?(c&3)===0:true,"Noncanonical base64 padding");
  }
  return out;
}
function parseHostedEvidenceLogs(logs) {
  requireEvidence(Array.isArray(logs) && logs.length>0 && logs.length<=32,"Expected1to32 job logs");
  const parts=new Map(); let common=null;
  for(const item of logs) {
    requireEvidence(item && typeof item.content==="string" && item.content.length<=4*1024*1024,"Oversized/missing job log");
    let begin=null,end=null,inside=false,body=[];
    for(let line of item.content.split("\n")) {
      if(line.endsWith("\r"))line=line.slice(0,-1);
      line=line.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,"");
      if(line.startsWith("JAIN440D_EXPORT_BEGIN ")) {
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
  const base64=b64.join(""),bytes=decodeBase64(base64);
  requireEvidence(bytes.length===common.archive_bytes&&bytes.length<=16*1024*1024&&sha256Bytes(bytes)===common.archive_sha256,"Owned archive digest/size mismatch");
  return {schema:"jain-440d-cloud-received-log-transport/v1",transport_verification:"all-parts-full-text-and-archive-digests-verified",proof_acceptance:"independent-review-required",consumer:common.consumer,
    archive_bytes:bytes.length,archive_sha256:common.archive_sha256,archive_base64:base64,payload_sha256:common.payload_sha256,payload_bytes:common.payload_bytes,
    parts:ordered.map(x=>({job_id:x.job_id,...x.descriptor})),files};
}


function selftestHostedEvidenceParser() {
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
  const common={consumer:{GITHUB_RUN_ID:"fixture"},...ainfo,payload_bytes:utf8Bytes(payload).length,payload_sha256:sha256Bytes(utf8Bytes(payload)),part_count:2};
  const groups=[lines.slice(0,3),lines.slice(3)];
  const logs=groups.map((rows,index)=>{
    const text=rows.join("\n")+"\n", bytes=utf8Bytes(text);
    const part={index,path:"part-"+String(index).padStart(3,"0")+".txt",bytes:bytes.length,lines:rows.length,weighted_log_bytes:bytes.length+64*rows.length,sha256:sha256Bytes(bytes)};
    const frame=JSON.stringify({...common,part});
    const log=["ordinary log","JAIN440D_EXPORT_BEGIN "+frame,...rows,"JAIN440D_EXPORT_END "+frame,"post job"];
    return {job_id:index,content:log.map(s=>"2026-12-10T00:00:00.1234567Z "+s).join("\r\n")+"\r\n"};
  });
  const result=parseHostedEvidenceLogs(logs);
  requireEvidence(result.files[info.path].text===original && result.archive_base64===b64&&result.parts.length===2,"Complete fixture roundtrip failed");
  const negative=[
    logs.slice(0,1),
    [logs[0],logs[0]],
    [logs[0],{...logs[1],content:logs[1].content.replace("JAIN440D_TEXT 1","JAIN440D_TEXT 9")}],
    [logs[0],{...logs[1],content:logs[1].content.replace("JAIN440D_EXPORT_END ","JAIN440D_MISSING_END ")}],
    [logs[0],{...logs[1],content:logs[1].content.replace(b64,b64.slice(0,-4)+"AAAA")}]
  ];
  for(const bad of negative) { let rejected=false;try{parseHostedEvidenceLogs(bad);}catch{rejected=true;} requireEvidence(rejected,"Malformed/missing/tampered fixture accepted"); }
  requireEvidence(bytesHex(decodeBase64("AAEC/w=="))==="000102ff","Base64 vector mismatch");
  for(const bad of ["A===","AB==","AAB=","AAEC/w","AAEC_w=="]){let rejected=false;try{decodeBase64(bad);}catch{rejected=true;}requireEvidence(rejected,"Malformed base64 accepted");}
  requireEvidence(sha256Bytes(utf8Bytes(""))==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","SHA empty vector mismatch");
  requireEvidence(sha256Bytes(utf8Bytes("abc"))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","SHA abc vector mismatch");
  requireEvidence(sha256Bytes(utf8Bytes("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"))==="248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1","SHA multiblock vector mismatch");
  requireEvidence(bytesHex(utf8Bytes("∀α→β😀"))==="e28880ceb1e28692ceb2f09f9880","UTF8 vector mismatch");
  return {complete_unicode_text_and_binary_fixture:"passed",split_parts:2,malformed_transport_cases:5,malformed_base64_cases:5,sha256_standard_vectors:3,utf8_vector:"passed",actual_producer_evidence:"not-received"};
}
if (typeof module !== "undefined" && module.exports) module.exports={parseHostedEvidenceLogs,selftestHostedEvidenceParser};
if (typeof process !== "undefined" && process.argv.includes("--selftest")) console.log(JSON.stringify(selftestHostedEvidenceParser()));
