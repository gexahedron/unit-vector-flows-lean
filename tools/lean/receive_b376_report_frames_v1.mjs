// Portable, filesystem-free verification of B376 report frames.
// Requires JSON.parse reviver context.source to preserve exact wide integers.
// This verifies transport integrity; it does not grant mathematical acceptance.

function b376Transport() {
  function utf8(s) {
    const e=encodeURIComponent(s), a=[];
    for(let i=0;i<e.length;i++) {
      if(e[i]==="%"){a.push(parseInt(e.slice(i+1,i+3),16));i+=2;}
      else a.push(e.charCodeAt(i));
    }
    return Uint8Array.from(a);
  }
  function decodeUtf8(a) {
    let e="";
    for(const x of a)e+="%"+x.toString(16).padStart(2,"0");
    return decodeURIComponent(e);
  }
  function sha256(a) {
    const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
    const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
    const n=Math.ceil((a.length+9)/64)*64, m=new Uint8Array(n);m.set(a);m[a.length]=0x80;
    const hi=Math.floor(a.length/0x20000000), lo=(a.length*8)>>>0;
    for(let j=0;j<4;j++){m[n-8+j]=(hi>>>(24-8*j))&255;m[n-4+j]=(lo>>>(24-8*j))&255;}
    const w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));
    for(let off=0;off<n;off+=64){
      for(let j=0;j<16;j++){const i=off+4*j;w[j]=((m[i]<<24)|(m[i+1]<<16)|(m[i+2]<<8)|m[i+3])>>>0;}
      for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(r(x,7)^r(x,18)^(x>>>3))+w[j-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;}
      let [aa,b,c,d,e,f,g,hh]=h;
      for(let j=0;j<64;j++){
        const t1=(hh+(r(e,6)^r(e,11)^r(e,25))+((e&f)^((~e)&g))+k[j]+w[j])>>>0;
        const t2=((r(aa,2)^r(aa,13)^r(aa,22))+((aa&b)^(aa&c)^(b&c)))>>>0;
        hh=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=aa;aa=(t1+t2)>>>0;
      }
      const z=[aa,b,c,d,e,f,g,hh];for(let j=0;j<8;j++)h[j]=(h[j]+z[j])>>>0;
    }
    return h.map(x=>x.toString(16).padStart(8,"0")).join("");
  }
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  function b64encode(a){
    let s="";
    for(let i=0;i<a.length;i+=3){
      const x=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);
      s+=alphabet[(x>>>18)&63]+alphabet[(x>>>12)&63]+(i+1<a.length?alphabet[(x>>>6)&63]:"=")+(i+2<a.length?alphabet[x&63]:"=");
    }return s;
  }
  function b64decode(s){
    if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid base64");
    const size=s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0),a=new Uint8Array(size);let o=0;
    for(let i=0;i<s.length;i+=4){
      const x=(alphabet.indexOf(s[i])<<18)|(alphabet.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:alphabet.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:alphabet.indexOf(s[i+3]));
      if(o<size)a[o++]=(x>>>16)&255;if(o<size)a[o++]=(x>>>8)&255;if(o<size)a[o++]=x&255;
    }
    if(b64encode(a)!==s)throw Error("Noncanonical base64");return a;
  }
  return {utf8,decodeUtf8,sha256,b64encode,b64decode};
}

const makeB376FrameReader = function(){
 const tag="__b376_exact_json_number__";
 const scalar=(value)=>JSON.stringify(value).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const keyCompare=(a,b)=>{
  const x=Array.from(a,c=>c.codePointAt(0)),y=Array.from(b,c=>c.codePointAt(0));
  for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];
  return x.length-y.length;
 };
 function canonical(value){
  if(value===null||typeof value==="boolean"||typeof value==="string")return scalar(value);
  if(typeof value==="number"){if(!Number.isSafeInteger(value))throw Error("Unsafe unwrapped JSON number");return Object.is(value,-0)?"-0":String(value);}
  if(Array.isArray(value))return "["+value.map(canonical).join(",")+"]";
  if(typeof value==="object"){
   const keys=Object.keys(value);
   if(keys.length===1&&keys[0]===tag){if(typeof value[tag]!=="string"||!/^[-]?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?$/.test(value[tag]))throw Error("Invalid exact JSON number");return value[tag];}
   return "{"+keys.sort(keyCompare).map(k=>scalar(k)+":"+canonical(value[k])).join(",")+"}";
  }
  throw Error("Unsupported JSON value");
 }
 function parseCanonical(raw,newline=true){
  const parsed=JSON.parse(raw,(key,value,context)=>{
   if(key===tag)throw Error("Reserved exact-number key");
   if(typeof value==="number"){
    if(!context||typeof context.source!=="string")throw Error("Lossless JSON context unavailable");
    if(!Number.isSafeInteger(value)||context.source!==String(value))return {[tag]:context.source};
   }
   return value;
  });
  if(canonical(parsed)+(newline?"\n":"")!==raw)throw Error("Noncanonical or duplicate JSON");
  return parsed;
 }
 function validate(log,transport,expectedReceiver){
  const records=[];
  for(const [i,line]of log.split(/\r?\n/).entries()){
   const found=line.match(/(?:^|\s)(B376_REPORT_BEGIN|B376_REPORT_FRAME|B376_REPORT_END|B376_REPORT_REFUSED) (.*)$/);
   if(found)records.push({kind:found[1],raw:found[2],line:i+1});
  }
  if(records.some(r=>r.kind==="B376_REPORT_REFUSED"))throw Error("Receiver refused artifact");
  if(records.length<3||records[0].kind!=="B376_REPORT_BEGIN"||records.at(-1).kind!=="B376_REPORT_END")throw Error("Incomplete framed report");
  const header=parseCanonical(records[0].raw,false),last=parseCanonical(records.at(-1).raw,false);
  if(canonical(header)!==canonical(last))throw Error("Report header/footer mismatch");
  if(Object.keys(header).sort().join(",")!=="frames,payload_bytes,payload_encoding,payload_sha256,producer_run,receiver_sha256,schema")throw Error("Unexpected report header");
  if(header.schema!=="jain-b376-report-frames/v1"||header.payload_encoding!=="canonical-ascii-json"||header.producer_run!==48429366222||header.receiver_sha256!==expectedReceiver)throw Error("Wrong report source binding");
  if(!Number.isSafeInteger(header.payload_bytes)||header.payload_bytes<=0||header.payload_bytes>2097152||!Number.isSafeInteger(header.frames)||header.frames!==Math.ceil(header.payload_bytes/4096)||!/^[0-9a-f]{64}$/.test(header.payload_sha256))throw Error("Invalid report bounds");
  const body=records.slice(1,-1);
  if(body.length!==header.frames||body.some(r=>r.kind!=="B376_REPORT_FRAME"))throw Error("Wrong frame count");
  const payload=new Uint8Array(header.payload_bytes);
  for(let i=0;i<body.length;i++){
   const frame=parseCanonical(body[i].raw,false);
   const keys=Object.keys(frame).sort().join(",");
   if(keys!=="base64,bytes,frames,number,offset,payload_sha256,sha256"||frame.number!==i||frame.frames!==header.frames||frame.offset!==i*4096||frame.payload_sha256!==header.payload_sha256||frame.bytes!==Math.min(4096,payload.length-i*4096)||!/^[0-9a-f]{64}$/.test(frame.sha256))throw Error("Invalid frame metadata");
   const bytes=transport.b64decode(frame.base64);
   if(bytes.length!==frame.bytes||transport.sha256(bytes)!==frame.sha256)throw Error("Frame content mismatch");
   payload.set(bytes,frame.offset);
  }
  if(transport.sha256(payload)!==header.payload_sha256)throw Error("Complete payload mismatch");
  if(payload.some(b=>b>127))throw Error("Expected canonical ASCII JSON");
  const raw=transport.decodeUtf8(payload),report=parseCanonical(raw,true);
  if(report.schema!=="jain-b376-native-hosted-report/v1"||report.stage!=="report-only"||report.accepted!==false||report.receiver.source_sha256!==expectedReceiver||report.producer.run_id!==48429366222||report.producer.proof_commit!=="863f809080d7226119f55e3000227c1b39029333"||report.producer.workflow_commit!=="7139dd04e388897cac694b6640a7899404e10d1f")throw Error("Wrong decoded report binding");
  return {header,report,raw,framing:{first_line:records[0].line,last_line:records.at(-1).line,frames:header.frames,sha256:header.payload_sha256,bytes:payload.length}};
 }
 return {canonical,parseCanonical,validate};
};

export function receiveB376ReportFrames(log, expectedReceiverSha256) {
  return makeB376FrameReader().validate(log, b376Transport(), expectedReceiverSha256);
}
