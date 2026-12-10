/* Root-only verification of the separately scoped source-only owned-evidence archive.
 * No Node, filesystem, browser, network, or worker API is used.
 * Decompression is delegated to the separately pinned, unmodified pako vendor.
 * This verifies transport and receipts; mathematical acceptance remains external.
 */
const SourceOwnedArchive = (() => {
"use strict";
const MIB=1024*1024, MAX_SELECTED=256*MIB, MAX_METADATA=64*MIB;
const SOURCE_ARCHIVE_LIMITS=Object.freeze({equation57:32*MIB,coherent12:16*MIB});
const MAX_MANIFEST=MIB, MAX_PAX=4096, MAX_JSON_NODES=400000;
const VENDOR_SHA="ede2693a4a6a5126b9d35669062b358ecab6ae7b9b86a1cf302feb45a8514907";
const RECEIVER_SHA="7971f3741dd2a537f6f1d7f30a14baaba00fad812227c1acbf60bf000d9bbb95";
const HELPER_SHA="d780c697c4edaf9487bb6031ab555b8d9dcaf43f1dc38adc950224d8bc2c9667";
const REPOSITORY="gexahedron/unit-vector-flows-lean";
const SOURCE_SCOPES={
  "equation57": {
    "action": "continuation-maps--breaking-equation-continuity",
    "audit": "JainFirst.Unconditional.ContinuationEquationContinuity.Audit",
    "roots": [
      "JainFirst.Unconditional.ContinuationEquationContinuity.Audit",
      "JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass",
      "JainFirst.Unconditional.ContinuationEquationContinuity.CompactContinuity",
      "JainFirst.Unconditional.ContinuationEquationContinuity.CompactSelection",
      "JainFirst.Unconditional.ContinuationEquationContinuity.CompactSourceGauge",
      "JainFirst.Unconditional.ContinuationEquationContinuity.EquationCoefficientOffset",
      "JainFirst.Unconditional.ContinuationEquationContinuity.EquationContinuity",
      "JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeContinuity",
      "JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeReaders",
      "JainFirst.Unconditional.ContinuationEquationContinuity.EquationModel",
      "JainFirst.Unconditional.ContinuationEquationContinuity.EquationNativeContinuity",
      "JainFirst.Unconditional.ContinuationEquationContinuity.EquationOffset",
      "JainFirst.Unconditional.ContinuationEquationContinuity.EquationRepresentative",
      "JainFirst.Unconditional.ContinuationEquationContinuity.EquationRetainedOffset",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FrameJointSmooth",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesActual",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesCanonical",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsBound",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsExterior",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsFeatures",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsFixed",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMoving",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMovingCore",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMovingExterior",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMovingReadout",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsReadout",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjection",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjectionProfiles",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesRawJoint",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesSections",
      "JainFirst.Unconditional.ContinuationEquationContinuity.FramesSplice",
      "JainFirst.Unconditional.ContinuationEquationContinuity.JointStripJets",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingCanonical",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingClass",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingContinuity",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingEquationContinuity",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingJetsBound",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingJetsFixed",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingPaper",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingSections",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingSourceGauge",
      "JainFirst.Unconditional.ContinuationEquationContinuity.MovingSpliceFormula",
      "JainFirst.Unconditional.ContinuationEquationContinuity.NativeTube",
      "JainFirst.Unconditional.ContinuationEquationContinuity.OffsetSupport",
      "JainFirst.Unconditional.ContinuationEquationContinuity.Paper",
      "JainFirst.Unconditional.ContinuationEquationContinuity.PaperCompact",
      "JainFirst.Unconditional.ContinuationEquationContinuity.PaperStatement",
      "JainFirst.Unconditional.ContinuationEquationContinuity.Preglue",
      "JainFirst.Unconditional.ContinuationEquationContinuity.PreglueCompactification",
      "JainFirst.Unconditional.ContinuationEquationContinuity.PreglueJoint",
      "JainFirst.Unconditional.ContinuationEquationContinuity.PreglueJointSmooth",
      "JainFirst.Unconditional.ContinuationEquationContinuity.PreglueSmooth",
      "JainFirst.Unconditional.ContinuationEquationContinuity.Retained",
      "JainFirst.Unconditional.ContinuationEquationContinuity.StripJetTranslation"
    ]
  },
  "coherent12": {
    "action": "continuation-maps--breaking-coherent-corrections",
    "audit": "JainFirst.Unconditional.ContinuationCoherentCorrections.CoreAudit440d",
    "roots": [
      "JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.CoreAudit440d",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.Finite",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.Framed",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteContinuity",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.GaugeContinuity",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.Newton",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalContinuity",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite",
      "JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity"
    ]
  }
};
const FACETS=[".olean",".olean.private",".olean.server",".ilean",".ir",".ir.sig"];
const HEX=/^[0-9a-f]{64}$/, GIT=/^[0-9a-f]{40}$/;
function requireEvidence(ok,message){if(!ok)throw new Error("OwnedArchive: "+message);}
function object(v){return v!==null&&typeof v==="object"&&!Array.isArray(v);}
function positiveInteger(n,max){return Number.isSafeInteger(n)&&n>=0&&n<=max;}
function exactKeys(value,keys){return object(value)&&Object.keys(value).length===keys.length&&keys.every(k=>Object.hasOwn(value,k));}
function same(a,b){if(a===b)return true;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>same(x,b[i]));return object(a)&&object(b)&&same(Object.keys(a).sort(),Object.keys(b).sort())&&Object.keys(a).every(k=>same(a[k],b[k]));}
function sameSet(a,b){return Array.isArray(a)&&a.length===b.length&&new Set(a).size===a.length&&same([...a].sort(),[...b].sort());}
function safePath(s){requireEvidence(typeof s==="string"&&s.length>0&&s.length<=2048&&/^[\x20-\x7e]+$/.test(s)&&!s.includes("\\")&&!s.includes(":")&&!s.startsWith("/")&&s.split("/").every(p=>p!==""&&p!=="."&&p!==".."),"unsafe/noncanonical archive path");return s;}
const K = [0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
class SHA256 {
  constructor(){this.h=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]);this.w=new Uint32Array(64);this.buffer=new Uint8Array(64);this.used=0;this.length=0;this.done=false;}
  block(data,offset){const W=this.w,r=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<16;i++){const p=offset+i*4;W[i]=((data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3])>>>0;}for(let i=16;i<64;i++){const x=W[i-15],y=W[i-2];W[i]=(W[i-16]+(r(x,7)^r(x,18)^(x>>>3))+W[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;}let[a,b,c,d,e,f,g,h]=this.h;for(let i=0;i<64;i++){const t1=(h+(r(e,6)^r(e,11)^r(e,25))+((e&f)^(~e&g))+K[i]+W[i])>>>0,t2=((r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)this.h[i]=(this.h[i]+v[i])>>>0;}
  update(data){requireEvidence(!this.done&&data instanceof Uint8Array,"invalid SHA update");this.length+=data.length;requireEvidence(this.length<=512*MIB,"SHA input bound");let p=0;if(this.used){const n=Math.min(64-this.used,data.length);this.buffer.set(data.subarray(0,n),this.used);this.used+=n;p=n;if(this.used===64){this.block(this.buffer,0);this.used=0;}}while(p+64<=data.length){this.block(data,p);p+=64;}if(p<data.length){this.buffer.set(data.subarray(p),0);this.used=data.length-p;}return this;}
  hex(){requireEvidence(!this.done,"SHA already finalized");this.done=true;this.buffer[this.used++]=128;if(this.used>56){this.buffer.fill(0,this.used);this.block(this.buffer,0);this.used=0;}this.buffer.fill(0,this.used,56);const d=new DataView(this.buffer.buffer);d.setUint32(56,Math.floor(this.length/0x20000000),false);d.setUint32(60,(this.length*8)>>>0,false);this.block(this.buffer,0);return Array.from(this.h,x=>x.toString(16).padStart(8,"0")).join("");}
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


function digest(data){return new SHA256().update(data).hex();}
function textDigest(text){return digest(utf8Bytes(text));}
function decodeUtf8(data){let out=[],units=[];const emit=n=>{if(n<65536)units.push(n);else{n-=65536;units.push(0xd800+(n>>>10),0xdc00+(n&1023));}if(units.length>=8192){out.push(String.fromCharCode(...units));units=[];}};for(let i=0;i<data.length;){let c=data[i++],n,need,min;if(c<128){emit(c);continue;}if(c>=194&&c<=223){n=c&31;need=1;min=128;}else if(c>=224&&c<=239){n=c&15;need=2;min=2048;}else if(c>=240&&c<=244){n=c&7;need=3;min=65536;}else throw new Error("OwnedArchive: invalid UTF-8");requireEvidence(i+need<=data.length,"truncated UTF-8");while(need--){c=data[i++];requireEvidence((c&192)===128,"invalid UTF-8 continuation");n=(n<<6)|(c&63);}requireEvidence(n>=min&&n<=0x10ffff&&!(n>=0xd800&&n<=0xdfff),"noncanonical UTF-8");emit(n);}if(units.length)out.push(String.fromCharCode(...units));return out.join("");}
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

function parseJSON(text,lossless){
  requireEvidence(typeof text==="string"&&text.length<=MAX_METADATA,"JSON text bound");
  let p=0,nodes=0;const numberPattern=/-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/y;const tokens=[],space=()=>{while(p<text.length&&/[ \t\r\n]/.test(text[p]))p++;};
  function string(){const start=p++;for(;;){requireEvidence(p<text.length,"unterminated JSON string");const c=text[p++];if(c==='"'){const s=JSON.parse(text.slice(start,p));for(let i=0;i<s.length;i++){const u=s.charCodeAt(i);if(u>=0xd800&&u<=0xdbff){const v=s.charCodeAt(++i);requireEvidence(v>=0xdc00&&v<=0xdfff,"unpaired JSON surrogate");}else requireEvidence(!(u>=0xdc00&&u<=0xdfff),"unpaired JSON surrogate");}return s;}requireEvidence(c.charCodeAt(0)>=32,"JSON control character");if(c==="\\"){requireEvidence(p<text.length,"truncated JSON escape");const e=text[p++];if(e==="u"){requireEvidence(/^[0-9a-fA-F]{4}$/.test(text.slice(p,p+4)),"invalid JSON unicode escape");p+=4;}else requireEvidence('"\\/bfnrt'.includes(e),"invalid JSON escape");}}}
  function value(path,depth){requireEvidence(depth<=64&&++nodes<=MAX_JSON_NODES,"JSON depth/node bound");space();const c=text[p];if(c==='"')return string();if(c==="{"){p++;const result=Object.create(null);space();if(text[p]==="}"){p++;return result;}for(;;){space();requireEvidence(text[p]==='"',"JSON object key required");const key=string();requireEvidence(!Object.hasOwn(result,key),"duplicate JSON key");space();requireEvidence(text[p++]===":","JSON colon required");result[key]=value([...path,key],depth+1);space();const end=text[p++];if(end==="}")return result;requireEvidence(end===",","JSON object separator required");}}
    if(c==="["){p++;const result=[];space();if(text[p]==="]"){p++;return result;}for(;;){result.push(value([...path,result.length],depth+1));space();const end=text[p++];if(end==="]")return result;requireEvidence(end===",","JSON array separator required");}}
    for(const [word,result]of [["true",true],["false",false],["null",null]])if(text.startsWith(word,p)){p+=word.length;return result;}
    numberPattern.lastIndex=p;const match=numberPattern.exec(text);requireEvidence(match,"invalid JSON value");const token=match[0];requireEvidence(token.length<=1024,"JSON number token bound");p+=token.length;const integer=/^-?(?:0|[1-9][0-9]*)$/.test(token);if(lossless){tokens.push({path,token,integer});return token;}const number=Number(token);requireEvidence(Number.isFinite(number)&&(!integer||Number.isSafeInteger(number)),"unsafe metadata JSON number");return number;
  }
  const result=value([],0);space();requireEvidence(p===text.length,"trailing/invalid JSON syntax");return lossless?{value:result,number_tokens:tokens,original_text:text}:result;
}
function parseLosslessJson(text){return parseJSON(text,true);}
function row(row){requireEvidence(exactKeys(row,["bytes","sha256"])&&positiveInteger(row.bytes,MAX_SELECTED)&&HEX.test(row.sha256),"invalid inventory size/hash");return row;}
function checkedText(files,name,max=MAX_METADATA){const file=files[name];requireEvidence(exactKeys(file,["text","bytes","sha256"])&&typeof file.text==="string"&&positiveInteger(file.bytes,max)&&HEX.test(file.sha256),"missing/bounded original text");const bytes=utf8Bytes(file.text);requireEvidence(bytes.length===file.bytes&&digest(bytes)===file.sha256,"original text hash/size differs");return file;}
function pythonIdentityJSON(value){if(typeof value==="string")return JSON.stringify(value).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));if(value===null||typeof value==="boolean")return JSON.stringify(value);if(Array.isArray(value))return"["+value.map(pythonIdentityJSON).join(", ")+"]";requireEvidence(object(value),"unexpected identity JSON value");return"{"+Object.keys(value).sort().map(k=>pythonIdentityJSON(k)+": "+pythonIdentityJSON(value[k])).join(", ")+"}";}
function paxPathRecord(path){const body="path="+path+"\n";let n=body.length+3;for(;;){const next=String(n).length+1+body.length;if(next===n)return String(n)+" "+body;n=next;}}
class TarReader {
  constructor(expected,texts,limit){this.expected=expected;this.texts=texts;this.limit=limit;this.total=0;this.regular=0;this.headers=0;this.paxCount=0;this.state="header";this.header=new Uint8Array(512);this.used=0;this.current=null;this.padding=0;this.pax=null;this.endZeros=0;this.seen=new Set();this.members=[];this.captured=Object.create(null);this.order=Object.keys(expected).sort();}
  field(b,start,length){const a=b.subarray(start,start+length);let end=a.indexOf(0);if(end<0)end=a.length;requireEvidence(a.subarray(end).every(x=>x===0)&&a.subarray(0,end).every(x=>x>=32&&x<=126),"noncanonical tar text field");return String.fromCharCode(...a.subarray(0,end));}
  octal(b,start,length){const a=b.subarray(start,start+length);requireEvidence(a[length-1]===0&&a.subarray(0,length-1).every(x=>x>=48&&x<=55),"unsupported tar numeric field");const n=parseInt(String.fromCharCode(...a.subarray(0,length-1)),8);requireEvidence(Number.isSafeInteger(n),"tar number bound");return n;}
  begin(b){if(b.every(x=>x===0)){requireEvidence(this.pax===null,"orphan PAX header");this.state="end";this.endZeros=512;return;}
    requireEvidence(++this.headers<=2*this.order.length,"tar header count bound");
    const sum=b.reduce((a,x,i)=>a+(i>=148&&i<156?32:x),0);
    requireEvidence(b[154]===0&&b[155]===32&&b.subarray(148,154).every(x=>x>=48&&x<=55)&&parseInt(String.fromCharCode(...b.subarray(148,154)),8)===sum,"tar checksum differs");
    requireEvidence(String.fromCharCode(...b.subarray(257,265))==="ustar\0"+"00","unsupported tar magic/version");
    requireEvidence(b.subarray(157,257).every(x=>x===0)&&b.subarray(265,512).every(x=>x===0),"tar link/owner/device/prefix extension refused");
    const name=this.field(b,0,100),mode=this.octal(b,100,8),uid=this.octal(b,108,8),gid=this.octal(b,116,8),size=this.octal(b,124,12),mtime=this.octal(b,136,12),type=b[156];
    requireEvidence(uid===0&&gid===0&&mtime===0,"tar metadata differs from helper");
    if(type===120){requireEvidence(this.pax===null&&name==="././@PaxHeader"&&mode===0&&size>0&&size<=MAX_PAX&&++this.paxCount<=this.order.length,"unsupported PAX header");this.current={kind:"pax",size,remaining:size,chunks:[]};}
    else{requireEvidence(type===48&&mode===0o644,"link/nonregular/unsupported tar entry");const path=this.pax===null?name:this.pax;
      if(this.pax!==null)requireEvidence(path.length>100&&name===path.slice(0,100),"PAX path rewrites header");else requireEvidence(name.length<=100,"long path lacks PAX");
      this.pax=null;safePath(path);requireEvidence(Object.hasOwn(this.expected,path)&&!this.seen.has(path),"foreign/duplicate tar member");requireEvidence(path===this.order[this.regular++],"tar member order differs from helper");
      const info=this.expected[path];requireEvidence(size===info.bytes,"tar member size differs from manifest");this.seen.add(path);
      const capture=path==="checkpoint.json"||path==="checkpoint.sha256";if(capture)requireEvidence(size<=MAX_METADATA,"checkpoint capture bound");
      this.current={kind:"file",name:path,size,remaining:size,hash:new SHA256(),chunks:capture?[]:null};}
    this.state="body";if(size===0)this.finishBody();
  }
  finishBody(){const c=this.current;if(c.kind==="pax"){const data=new Uint8Array(c.size);let p=0;for(const part of c.chunks){data.set(part,p);p+=part.length;}requireEvidence(data.every(x=>x>=32&&x<=126||x===10),"unsupported PAX encoding");const s=String.fromCharCode(...data),match=/^([1-9][0-9]*) path=([^\n]+)\n$/.exec(s);requireEvidence(match&&Number(match[1])===data.length,"unsupported/multiple PAX records");const path=safePath(match[2]);requireEvidence(path.length>100&&s===paxPathRecord(path)&&Object.hasOwn(this.expected,path),"noncanonical/foreign PAX path");this.pax=path;}
    else{const sha=c.hash.hex();requireEvidence(sha===this.expected[c.name].sha256,"tar body SHA-256 differs");this.members.push({path:c.name,bytes:c.size,sha256:sha});if(c.chunks){const data=new Uint8Array(c.size);let p=0;for(const part of c.chunks){data.set(part,p);p+=part.length;}this.captured[c.name]={text:decodeUtf8(data),bytes:data.length,sha256:sha};}}
    this.padding=(512-c.size%512)%512;this.current=null;this.state=this.padding?"padding":"header";
  }
  push(chunk){requireEvidence(chunk instanceof Uint8Array&&chunk.length<=65536,"inflater output chunk bound");requireEvidence(this.total+chunk.length<=this.limit,"tar expansion bound exceeded");this.total+=chunk.length;let p=0;while(p<chunk.length){if(this.state==="end"){const rest=chunk.subarray(p);requireEvidence(rest.every(x=>x===0),"nonzero trailing tar data");this.endZeros+=rest.length;return;}if(this.state==="header"){const n=Math.min(512-this.used,chunk.length-p);this.header.set(chunk.subarray(p,p+n),this.used);this.used+=n;p+=n;if(this.used===512){this.used=0;this.begin(this.header);}continue;}if(this.state==="padding"){const n=Math.min(this.padding,chunk.length-p);requireEvidence(chunk.subarray(p,p+n).every(x=>x===0),"nonzero tar body padding");this.padding-=n;p+=n;if(this.padding===0)this.state="header";continue;}const c=this.current,n=Math.min(c.remaining,chunk.length-p),part=chunk.subarray(p,p+n);if(c.hash)c.hash.update(part);if(c.chunks)c.chunks.push(part.slice());c.remaining-=n;p+=n;if(c.remaining===0)this.finishBody();}}
  finish(){requireEvidence(this.state==="end"&&this.endZeros>=1024&&this.total%10240===0&&this.total===this.limit&&this.pax===null,"truncated/noncanonical tar ending");requireEvidence(this.seen.size===this.order.length&&this.regular===this.order.length&&this.order.every(x=>this.seen.has(x)),"incomplete tar inventory");return this.captured;}
}
function makeVerifier(vendorSource){
  requireEvidence(typeof vendorSource==="string"&&textDigest(vendorSource)===VENDOR_SHA,"pinned pako vendor bytes differ");
  const box={exports:{}};const pako=new Function("module","exports",vendorSource+"\nreturn module.exports;")(box,box.exports);
  requireEvidence(typeof pako.Inflate==="function","pako Inflate unavailable");
  return function verify(recovered,expected){
    requireEvidence(object(recovered)&&recovered.schema==="jain-440d-cloud-received-log-transport/v1"&&recovered.transport_verification==="all-parts-full-text-and-archive-digests-verified","reviewed source-only parser output required");
    requireEvidence(object(expected)&&typeof expected.pins_json==="string"&&Number.isSafeInteger(expected.receive_job_id),"independent pins/consumer required");
    requireEvidence(typeof expected.scope_preset==="string"&&Object.hasOwn(SOURCE_SCOPES,expected.scope_preset)&&recovered.scope_preset===expected.scope_preset,"unknown/mismatched source-only scope preset");
    const scope=SOURCE_SCOPES[expected.scope_preset],OWNED=scope.roots,count=OWNED.length,archiveLimit=SOURCE_ARCHIVE_LIMITS[expected.scope_preset];
    const consumerKeys=["GITHUB_REPOSITORY","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_SHA"];
    requireEvidence(exactKeys(expected.consumer,consumerKeys)&&expected.consumer.GITHUB_REPOSITORY===REPOSITORY&&consumerKeys.every(k=>typeof expected.consumer[k]==="string")&&/^[0-9]+$/.test(expected.consumer.GITHUB_RUN_ID)&&/^[0-9]+$/.test(expected.consumer.GITHUB_RUN_ATTEMPT)&&GIT.test(expected.consumer.GITHUB_SHA)&&same(recovered.consumer,expected.consumer),"independent consumer binding differs");
    requireEvidence(Array.isArray(recovered.parts)&&recovered.parts.length>0&&recovered.parts.length<=32&&recovered.parts[0].index===0&&recovered.parts[0].job_id===expected.receive_job_id,"receiving job binding differs");
    const files=recovered.files;requireEvidence(object(files)&&Object.keys(files).length===count+9,"expected complete preset text files");
    const manifestFile=checkedText(files,"consumer-manifest.json",MAX_MANIFEST),reportFile=checkedText(files,"receiver-report.json"),pinsFile=checkedText(files,"expected-pins.json");
    requireEvidence(pinsFile.text===expected.pins_json,"independently pinned input bytes differ");
    const manifest=parseJSON(manifestFile.text,false),report=parseJSON(reportFile.text,false),pins=parseJSON(pinsFile.text,false);
    requireEvidence(pins.schema==="jain-440d-hosted-receiver-pins/v1"&&pins.repository===REPOSITORY&&pins.scope_preset===expected.scope_preset&&object(pins.source_sha256)&&sameSet(Object.keys(pins.source_sha256),OWNED)&&OWNED.every(m=>HEX.test(pins.source_sha256[m])),"pinned source scope differs");
    for(const key of ["head_sha","integration_commit","workflow_sha","owned_source_commit","validation_tree","integration_tree"])requireEvidence(GIT.test(pins[key]),"invalid independent Git pin");
    requireEvidence(manifest.schema==="jain-440d-owned-consumer-manifest/v1"&&manifest.scope_preset===expected.scope_preset&&same(manifest.consumer,expected.consumer)&&manifest.producer_run_id===pins.run_id&&manifest.producer_attempt===pins.run_attempt&&manifest.producer_integration_commit===pins.integration_commit&&manifest.receiver_sha256===RECEIVER_SHA&&manifest.transport_helper_sha256===HELPER_SHA&&manifest.proof_acceptance==="independent-review-required","consumer manifest provenance differs");
    requireEvidence(report.schema==="jain-440d-hosted-filtered-checkpoint/v1"&&report.scope_preset===expected.scope_preset&&report.transport_status==="verified-complete-archive"&&report.mode==="final"&&report.receiver_sha256===RECEIVER_SHA&&report.reported_complete_fresh_pass===true&&report.proof_acceptance==="not-performed-independent-review-required","reviewed final receiver report required");
    for(const key of ["repository","run_id","run_attempt","artifact_id","head_sha","integration_commit","owned_source_commit","outer_zip_sha256","outer_zip_bytes"])requireEvidence(report[key]===pins[key],"receiver/expected producer binding differs");
    requireEvidence(report.actual_gate_root_count===count&&report.reported_record_count===count&&sameSet(report.actual_gate_roots,Object.keys(pins.source_sha256))&&same(report.actual_audits,[scope.audit])&&report.control_status==="strict-roots-passed-review-required"&&report.intended_owned_root_count===count&&report.exported_owned_root_count===count&&report.complete_owned_root_count===count&&report.exported_owned_log_count===count&&report.exported_owned_facet_count===6*count&&sameSet(report.intended_owned_roots,OWNED)&&sameSet(report.exported_owned_roots,OWNED)&&sameSet(report.complete_owned_roots,OWNED)&&sameSet(manifest.exported_owned_roots,OWNED)&&sameSet(manifest.actual_gate_roots,Object.keys(pins.source_sha256))&&report.dependency_binary_bodies_exported===false&&report.peer_raw_archive_exported===false,"receiver/manifest scope differs");
    const exported=report.exported_files;requireEvidence(object(exported)&&Object.keys(exported).length===7*count+9&&object(manifest.files)&&Object.keys(manifest.files).length===7*count+10,"archive inventory counts differ");
    const plans=Object.keys(exported).filter(x=>/^runs\/[0-9]+\/plan\.json$/.test(x));requireEvidence(plans.length===1,"unique actual run prefix missing");const prefix=plans[0].slice(0,-10);
    const metadataNames=["plan.json","summary.json","strict-results.json","strict-inherited.json"].map(n=>prefix+"/"+n);
    const logNames=OWNED.map(m=>prefix+"/logs/"+m+".log"),facetNames=OWNED.flatMap(m=>FACETS.map(s=>prefix+"/strict/"+m.replaceAll(".","/")+s));
    const expectedNames=["checkpoint.json","checkpoint.sha256","provider/artifact.json","provider/run.json","expected-pins.json",...metadataNames,...logNames,...facetNames];
    requireEvidence(sameSet(Object.keys(exported),expectedNames)&&sameSet(Object.keys(manifest.files),[...expectedNames,"receiver-report.json"])&&sameSet(Object.keys(files),["receiver-report.json","consumer-manifest.json","provider/artifact.json","provider/run.json","expected-pins.json",...metadataNames,...logNames]),"unexpected/missing selected archive path");
    const entries=Object.create(null);let selected=0;
    for(const path of expectedNames){safePath(path);const info=row(exported[path]);requireEvidence(same(info,row(manifest.files[path])),"manifest/receiver file row differs");entries[path]=info;selected+=info.bytes;}
    requireEvidence(selected===report.selected_bytes&&selected+reportFile.bytes<=MAX_SELECTED,"selected output budget differs");
    requireEvidence(same(row(manifest.files["receiver-report.json"]),{bytes:reportFile.bytes,sha256:reportFile.sha256}),"receiver report body binding differs");
    entries["receiver-report.json"]={bytes:reportFile.bytes,sha256:reportFile.sha256};entries["consumer-manifest.json"]={bytes:manifestFile.bytes,sha256:manifestFile.sha256};
    for(const path of Object.keys(files)){const text=checkedText(files,path);requireEvidence(same(entries[path],{bytes:text.bytes,sha256:text.sha256}),"text/archive expected row differs");}
    let tarBytes=1024;for(const [path,info]of Object.entries(entries)){tarBytes+=512+Math.ceil(info.bytes/512)*512;if(path.length>100)tarBytes+=512+Math.ceil(paxPathRecord(path).length/512)*512;}tarBytes=Math.ceil(tarBytes/10240)*10240;
    requireEvidence(tarBytes<=MAX_SELECTED+MAX_MANIFEST+MIB,"hard tar expansion bound");
    requireEvidence(positiveInteger(recovered.archive_bytes,archiveLimit)&&recovered.archive_bytes>=18&&HEX.test(recovered.archive_sha256),"compressed archive bounds");
    const archive=decodeBase64(recovered.archive_base64,archiveLimit);requireEvidence(archive.length===recovered.archive_bytes&&digest(archive)===recovered.archive_sha256,"compressed archive hash/size differs");
    requireEvidence(same(Array.from(archive.subarray(0,10)),[31,139,8,0,0,0,0,0,2,255]),"gzip header differs from deterministic helper");
    const tar=new TarReader(entries,files,tarBytes),inflater=new pako.Inflate({windowBits:31,chunkSize:65536});let outputChunks=0;
    inflater.onData=chunk=>{outputChunks++;tar.push(chunk);};
    const ok=inflater.push(archive,true);
    requireEvidence(ok&&inflater.ended&&inflater.err===0&&inflater.strm.avail_in===0&&inflater.strm.next_in===archive.length&&inflater.strm.total_in===archive.length&&inflater.strm.total_out===tar.total,"incomplete/concatenated/trailing gzip stream");
    const footer=new DataView(archive.buffer,archive.byteOffset+archive.length-4,4).getUint32(0,true);requireEvidence(footer===tar.total,"gzip ISIZE differs");
    const captured=tar.finish();const original=Object.assign(Object.create(null),files,captured);
    const checkpoint=parseJSON(captured["checkpoint.json"].text,false);
    const expectedProducer={GITHUB_REPOSITORY:REPOSITORY,GITHUB_RUN_ID:String(pins.run_id),GITHUB_RUN_ATTEMPT:String(pins.run_attempt),GITHUB_EVENT_NAME:"pull_request",GITHUB_SHA:pins.integration_commit,GITHUB_WORKFLOW_SHA:pins.workflow_sha};
    requireEvidence(checkpoint.schema==="jain-lean-checkpoint-v1"&&same(checkpoint.identity,pins.identity)&&same(checkpoint.producer,expectedProducer)&&checkpoint.source_commit===pins.integration_commit&&checkpoint.acceptance==="cache-and-progress-only","original checkpoint provenance differs");
    const inventory=checkpoint.files_sha256;requireEvidence(object(inventory)&&Object.keys(inventory).length>0&&Object.keys(inventory).length<300000&&!Object.hasOwn(inventory,"checkpoint.json"),"original checkpoint inventory bound");
    const abi=textDigest(pythonIdentityJSON(checkpoint.identity)).slice(0,32);
    for(const [path,sha]of Object.entries(inventory)){safePath(path);requireEvidence(HEX.test(sha)&&(path.startsWith("cache/"+abi+"/")||path.startsWith(prefix+"/")),"original checkpoint inventory scope/hash differs");}
    for(const path of [...metadataNames,...logNames,...facetNames])requireEvidence(inventory[path]===entries[path].sha256,"retained original member hash differs");
    requireEvidence(new RegExp("^"+report.inner_gzip_sha256+"  checkpoint\\.tar\\.gz\\n?$").test(captured["checkpoint.sha256"].text)&&HEX.test(report.inner_gzip_sha256),"original checkpoint checksum receipt differs");
    const metadata={checkpoint,receiver_report:report,consumer_manifest:manifest,pins,provider_artifact:parseJSON(files["provider/artifact.json"].text,false),provider_run:parseJSON(files["provider/run.json"].text,false)};
    requireEvidence(files["provider/artifact.json"].sha256===pins.artifact_metadata_sha256&&files["provider/run.json"].sha256===pins.run_metadata_sha256,"provider original-byte binding differs");
    const artifact=metadata.provider_artifact,run=metadata.provider_run;
    requireEvidence(Number.isSafeInteger(pins.run_id)&&pins.run_id>0&&Number.isSafeInteger(pins.run_attempt)&&pins.run_attempt>0&&Number.isSafeInteger(pins.artifact_id)&&pins.artifact_id>0&&run.id===pins.run_id&&run.run_attempt===pins.run_attempt&&run.head_sha===pins.head_sha&&run.event==="pull_request"&&run.path===".github/workflows/lean-ci.yml"&&run.head_repository.full_name===REPOSITORY&&run.repository.full_name===REPOSITORY&&run.status==="completed"&&run.conclusion==="success","original provider run provenance differs");
    requireEvidence(artifact.id===pins.artifact_id&&artifact.name==="lean-checkpoint-"+pins.run_attempt&&artifact.expired===false&&artifact.workflow_run.id===pins.run_id&&artifact.workflow_run.head_sha===pins.head_sha&&artifact.digest==="sha256:"+pins.outer_zip_sha256&&artifact.size_in_bytes===pins.outer_zip_bytes,"original artifact provenance differs");
    for(const [name,key]of [["plan.json","plan"],["summary.json","summary"],["strict-results.json","strict_results"],["strict-inherited.json","strict_inherited"]])metadata[key]=parseJSON(files[prefix+"/"+name].text,false);
    const plan=metadata.plan,summary=metadata.summary,records=metadata.strict_results.records,inherited=metadata.strict_inherited;
    requireEvidence(plan.schema==="jain-lean-checkpoint-v1"&&plan.action===scope.action&&plan.whole_project===false&&plan.source_commit===pins.integration_commit&&sameSet(plan.roots,Object.keys(pins.source_sha256))&&same(plan.source_sha256,pins.source_sha256)&&same(plan.audits,[scope.audit])&&same(summary.plan,plan)&&same(summary.identity,pins.identity)&&summary.status==="strict-roots-passed-review-required"&&summary.exit_code===0,"original plan/summary differs");
    requireEvidence(Array.isArray(records)&&records.length===count&&sameSet(records.map(r=>r.module),Object.keys(pins.source_sha256))&&same(metadata.strict_results.audits,plan.audits)&&sameSet(inherited.owned_roots,Object.keys(pins.source_sha256))&&inherited.inputs_stable===true,"original complete strict scope differs");
    for(const receipt of records){const module=receipt.module,outputs=receipt.outputs_sha256,stem="strict/"+module.replaceAll(".","/");
      requireEvidence(receipt.status==="passed"&&receipt.exit_code===0&&receipt.inputs_stable===true&&receipt.source_sha256===pins.source_sha256[module]&&receipt.compiler_sha256===pins.identity.compiler_sha256&&Array.isArray(receipt.compiler_command)&&receipt.compiler_command.includes("-DwarningAsError=true")&&receipt.compiler_command.includes("-j1")&&inventory[prefix+"/logs/"+module+".log"]===receipt.log_sha256&&object(outputs)&&sameSet(Object.keys(outputs),FACETS.map(s=>stem+s)),"original fresh compiler receipt differs");
      for(const [path,sha]of Object.entries(outputs))requireEvidence(inventory[prefix+"/"+path]===sha,"original output receipt differs");}
    requireEvidence(object(inherited.borrowed),"borrowed receipt map missing");
    for(const [path,info]of Object.entries(inherited.borrowed)){const at=path.indexOf("/strict/");requireEvidence(at>=0&&object(info)&&HEX.test(info.sha256),"invalid borrowed receipt");const relative=safePath(path.slice(at+8));requireEvidence(!Object.keys(pins.source_sha256).some(m=>relative.startsWith(m.replaceAll(".","/")+".")),"owned cached facet recorded as borrowed");}
    return {schema:"jain-440d-root-owned-archive/v1",transport_verification:"gzip-tar-all-selected-bodies-and-original-receipts-verified",proof_acceptance:"independent-review-required",scope_preset:expected.scope_preset,archive_base64:recovered.archive_base64,archive_sha256:recovered.archive_sha256,archive_bytes:archive.length,tar_bytes:tar.total,regular_members:tar.regular,pax_headers:tar.paxCount,inflater_output_chunks:outputChunks,maximum_inflater_chunk_bytes:65536,members:tar.members,original_texts:original,metadata,actual_run_prefix:prefix};
  };
}
return {makeVerifier,parseLosslessJson,sha256Bytes:digest,utf8Bytes,decodeUtf8,decodeBase64,SHA256,vendor_sha256:VENDOR_SHA};
})();
if(typeof module!=="undefined"&&module.exports)module.exports=SourceOwnedArchive;
