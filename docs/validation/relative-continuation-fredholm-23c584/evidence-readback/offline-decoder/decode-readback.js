
function parseFredholmReadback(log, expected = {}) {
  const need = (ok, message) => { if (!ok) throw new Error(message); };
  const keys = (v, names) => v && !Array.isArray(v) && typeof v === "object" &&
    JSON.stringify(Object.keys(v).sort()) === JSON.stringify([...names].sort());
  const hex = s => typeof s === "string" && /^[0-9a-f]{64}$/.test(s);
  const integer = n => Number.isSafeInteger(n);
  const safePath = s => typeof s === "string" && /^[A-Za-z0-9_.\/-]+$/.test(s) &&
    s.split("/").every(p => p !== "" && p !== "." && p !== "..");
  const canonical = v => {
    if (v === null || typeof v !== "object") return JSON.stringify(v);
    if (Array.isArray(v)) return "[" + v.map(canonical).join(",") + "]";
    return "{" + Object.keys(v).sort().map(k => JSON.stringify(k)+":"+canonical(v[k])).join(",") + "}";
  };
  need(typeof log === "string" && log.length <= 16 * 1024 * 1024, "Log bound");
  const records = [];
  for (const line of log.split("\n")) {
    const m = /^(?:\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z )?(FREDHOLM_READBACK_BEGIN|FREDHOLM_READBACK_CHUNK|FREDHOLM_READBACK_END) (\{.*\})\r?$/.exec(line);
    if (!m) continue;
    const value = JSON.parse(m[2]);
    need(canonical(value) === m[2], "Noncanonical or duplicate-key frame");
    records.push({tag:m[1], value});
  }
  need(records.length >= 2 && records[0].tag === "FREDHOLM_READBACK_BEGIN" &&
    records[records.length-1].tag === "FREDHOLM_READBACK_END", "Incomplete framing");
  const begin=records[0].value, end=records[records.length-1].value;
  const fields=["schema","request_sha256","metadata","files","export_bytes","mathematical_acceptance"];
  need(keys(begin,fields) && keys(end,[...fields,"chunks","transport_complete"]), "Manifest fields");
  need(begin.schema === "relative-fredholm-readback-23c584/v1" &&
    begin.mathematical_acceptance === "pending independent review" && hex(begin.request_sha256), "Manifest identity");
  need(keys(begin.metadata,["verification.json","evidence-files.json"]) &&
    Object.values(begin.metadata).every(hex), "Metadata identities");
  need(end.transport_complete === true && integer(end.chunks) && end.chunks >= 0, "Incomplete end");
  for (const field of fields) need(canonical(begin[field]) === canonical(end[field]), "End manifest mismatch");
  if (expected.request_sha256 !== undefined) need(begin.request_sha256 === expected.request_sha256, "Request binding");
  if (expected.metadata !== undefined) need(canonical(begin.metadata) === canonical(expected.metadata), "Metadata binding");
  need(Array.isArray(begin.files) && begin.files.length > 0 && begin.files.length <= 64, "File count");
  let total=0;
  const byPath=new Map();
  for(const row of begin.files) {
    need(keys(row,["path","bytes","sha256","start","end","whole_file"]), "Range fields");
    need(safePath(row.path) && !byPath.has(row.path) && hex(row.sha256), "Path/hash");
    need([row.bytes,row.start,row.end].every(integer) && 0 <= row.start && row.start <= row.end &&
      row.end <= row.bytes && row.bytes <= 90*1024*1024 &&
      (row.start < row.end || row.bytes === 0), "Range bounds");
    need(typeof row.whole_file === "boolean" && row.whole_file === (row.start===0 && row.end===row.bytes), "Whole-file flag");
    total += row.end-row.start;
    byPath.set(row.path,{row,parts:[],next:row.start});
  }
  need(integer(begin.export_bytes) && begin.export_bytes === total && total <= 4*1024*1024, "Export bound");
  if (expected.files !== undefined) need(canonical(begin.files) === canonical(expected.files), "File selection binding");
  let chunks=0, rowIndex=0;
  for(const frame of records.slice(1,-1)) {
    need(frame.tag === "FREDHOLM_READBACK_CHUNK", "Unexpected extra framing");
    const c=frame.value;
    need(keys(c,["path","offset","bytes","sha256","base64"]) && byPath.has(c.path), "Chunk fields/path");
    while(rowIndex < begin.files.length && byPath.get(begin.files[rowIndex].path).next === begin.files[rowIndex].end) rowIndex++;
    need(rowIndex < begin.files.length && c.path === begin.files[rowIndex].path, "Chunk order");
    const dst=byPath.get(c.path);
    need(integer(c.offset) && c.offset===dst.next && integer(c.bytes) && c.bytes>0 &&
      c.bytes===Math.min(8192,dst.row.end-dst.next) && hex(c.sha256), "Chunk range");
    const bytes=decodeReadbackBase64(c.base64);
    need(bytes.length===c.bytes && sha256(bytes)===c.sha256, "Chunk content/hash");
    dst.parts.push(bytes); dst.next+=bytes.length; chunks++;
  }
  need(chunks===end.chunks, "Chunk count");
  const files=[];
  for(const dst of byPath.values()) {
    need(dst.next===dst.row.end,"Missing chunk");
    const bytes=new Uint8Array(dst.row.end-dst.row.start);
    let p=0;for(const part of dst.parts){bytes.set(part,p);p+=part.length;}
    if(dst.row.whole_file) need(sha256(bytes)===dst.row.sha256,"Whole-file hash");
    files.push({...dst.row,content:bytes});
  }
  return {manifest:begin,files,chunks,transport_complete:true,mathematical_acceptance:false};
}
function encodeReadbackBase64(bytes) {
  const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  let out="";
  for(let i=0;i<bytes.length;i+=3){
    const a=bytes[i],b=bytes[i+1],c=bytes[i+2];
    out+=abc[a>>2]+abc[((a&3)<<4)|((b??0)>>4)]+
      (i+1<bytes.length?abc[((b&15)<<2)|((c??0)>>6)]:"=")+
      (i+2<bytes.length?abc[c&63]:"=");
  }
  return out;
}
function decodeReadbackBase64(s) {
  if(typeof s!=="string" || !/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))
    throw new Error("Invalid base64");
  const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const padding=s.endsWith("==")?2:s.endsWith("=")?1:0;
  const bytes=new Uint8Array(s.length/4*3-padding);let n=0;
  for(let i=0;i<s.length;i+=4){
    const a=abc.indexOf(s[i]),b=abc.indexOf(s[i+1]),c=s[i+2]==="="?0:abc.indexOf(s[i+2]),d=s[i+3]==="="?0:abc.indexOf(s[i+3]);
    if(n<bytes.length)bytes[n++]=(a<<2)|(b>>4);
    if(n<bytes.length)bytes[n++]=((b&15)<<4)|(c>>2);
    if(n<bytes.length)bytes[n++]=((c&3)<<6)|d;
  }
  if(encodeReadbackBase64(bytes)!==s)throw new Error("Noncanonical base64");
  return bytes;
}
function decodeReadbackUtf8(bytes) {
  const out=[];
  for(let i=0;i<bytes.length;){
    const a=bytes[i++];let cp,n,minimum;
    if(a<128){out.push(String.fromCodePoint(a));continue;}
    if(a>=0xc2 && a<=0xdf){cp=a&31;n=1;minimum=0x80;}
    else if(a>=0xe0 && a<=0xef){cp=a&15;n=2;minimum=0x800;}
    else if(a>=0xf0 && a<=0xf4){cp=a&7;n=3;minimum=0x10000;}
    else throw new Error("Invalid UTF-8 lead");
    if(i+n>bytes.length)throw new Error("Truncated UTF-8");
    for(let j=0;j<n;j++){const b=bytes[i++];if((b&0xc0)!==0x80)throw new Error("Invalid UTF-8 continuation");cp=(cp<<6)|(b&63);}
    if(cp<minimum || cp>0x10ffff || (cp>=0xd800 && cp<=0xdfff))throw new Error("Invalid UTF-8 scalar");
    out.push(String.fromCodePoint(cp));
  }
  return out.join("");
}
function assembleReadbackFile(fragments, expected) {
  if(!expected || !Number.isSafeInteger(expected.bytes) || expected.bytes<0 || expected.bytes>90*1024*1024 ||
    !/^[0-9a-f]{64}$/.test(expected.sha256) || !Array.isArray(fragments) || fragments.length===0 || (expected.bytes===0 && fragments.length!==1))
    throw new Error("Invalid assembly identity");
  const ordered=[...fragments].sort((a,b)=>a.start-b.start);
  const bytes=new Uint8Array(expected.bytes);let offset=0;
  for(const f of ordered){
    if(f.path!==expected.path || f.bytes!==expected.bytes || f.sha256!==expected.sha256 ||
      f.start!==offset || !Number.isSafeInteger(f.end) || f.end<f.start || f.end>expected.bytes ||
      f.content.length!==f.end-f.start || (f.end===f.start && expected.bytes!==0))
      throw new Error("Incomplete or overlapping assembly");
    bytes.set(f.content,offset);offset=f.end;
  }
  if(offset!==expected.bytes || sha256(bytes)!==expected.sha256)throw new Error("Assembly whole-file hash");
  return {path:expected.path,bytes:expected.bytes,sha256:expected.sha256,text:decodeReadbackUtf8(bytes)};
}
