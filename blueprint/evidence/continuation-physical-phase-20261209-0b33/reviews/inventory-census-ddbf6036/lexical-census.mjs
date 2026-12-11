// Source census only. This is not a Lean compiler or an acceptance gate.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";

function stripLeanCommentsAndStrings(src) {
  const out=src.split("");
  const wipe=(a,b)=>{for(let k=a;k<b;k++)if(out[k]!=="\n"&&out[k]!=="\r")out[k]=" ";};
  let i=0, blockDepth=0, mode="code", rawHashes="", commentCount=0,stringCount=0,maxBlockDepth=0;
  while(i<src.length){
    if(mode==="block"){
      if(src.startsWith("/-",i)){wipe(i,i+2);blockDepth++;maxBlockDepth=Math.max(maxBlockDepth,blockDepth);i+=2;}
      else if(src.startsWith("-/",i)){wipe(i,i+2);blockDepth--;i+=2;if(blockDepth===0)mode="code";}
      else {wipe(i,i+1);i++;}
      continue;
    }
    if(mode==="line"){if(src[i]==="\n"){mode="code";i++;}else{wipe(i,i+1);i++;}continue;}
    if(mode==="string"){
      if(src[i]==="\\"){wipe(i,Math.min(i+2,src.length));i+=2;}
      else if(src[i]==='"'){wipe(i,i+1);i++;mode="code";}
      else{wipe(i,i+1);i++;}
      continue;
    }
    if(mode==="raw"){
      const close='"'+rawHashes;
      if(src.startsWith(close,i)){wipe(i,i+close.length);i+=close.length;mode="code";}
      else{wipe(i,i+1);i++;}
      continue;
    }
    if(src.startsWith("/-",i)){mode="block";blockDepth=1;maxBlockDepth=Math.max(maxBlockDepth,1);commentCount++;wipe(i,i+2);i+=2;continue;}
    if(src.startsWith("--",i)){mode="line";commentCount++;wipe(i,i+2);i+=2;continue;}
    const raw=src.slice(i).match(/^r(#+)"/);
    if(raw){mode="raw";rawHashes=raw[1];stringCount++;wipe(i,i+raw[0].length);i+=raw[0].length;continue;}
    if(src[i]==='"'){mode="string";stringCount++;wipe(i,i+1);i++;continue;}
    i++;
  }
  if(mode!=="code"&&mode!=="line")throw new Error("Unterminated lexical region "+mode);
  return {text:out.join(""),commentCount,stringCount,maxBlockDepth};
}

function declarationCensus(owner, source) {
  const lexical=stripLeanCommentsAndStrings(source), stack=[], declarations=[], errors=[], parsedLines=new Set();
  const lines=lexical.text.split("\n");
  for(let i=0;i<lines.length;i++){
    const line=lines[i],m=line.match(/^\s*(?:(?:@\[[^\]]*\]|private|protected|noncomputable|public|unsafe|partial|nonrec)\s+)*(namespace|section|end|def|abbrev|theorem|lemma|opaque|axiom|structure|inductive|class)\b(?:\s+([^\s:(\[{=]+))?/);
    if(!m)continue;
    parsedLines.add(i+1);
    const kind=m[1],name=m[2]??"";
    if(kind==="namespace"||kind==="section"){stack.push({kind,name,line:i+1});continue;}
    if(kind==="end"){
      const top=stack.pop();
      if(!top)errors.push({line:i+1,issue:"Unmatched end"});
      else if(name&&name!==top.name)errors.push({line:i+1,issue:"End label mismatch",expected:top.name,actual:name});
      continue;
    }
    const ns=stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
    const head=name.startsWith("_root_.")?name.slice(7):[ns,name].filter(Boolean).join(".");
    const auditKind=["theorem","lemma"].includes(kind)?"theorem":["structure","inductive","class"].includes(kind)?"inductive":["def","abbrev","opaque"].includes(kind)?"definition":kind;
    const isPrivate=/\bprivate\b/.test(line);
    declarations.push({head,owner,kind:auditKind,syntax_kind:kind,line:i+1,private:isPrivate,generated:false});
    if(kind==="structure"||kind==="class")declarations.push({head:head+".mk",owner,kind:"constructor",syntax_kind:"structure-generated-constructor",line:i+1,private:isPrivate,generated:true});
  }
  for(const scope of stack)if(scope.kind==="namespace"||scope.name)errors.push({line:scope.line,issue:"Unclosed named scope",scope});
  const unparsedKeywordLines=[];
  for(let i=0;i<lines.length;i++)if(/\b(?:def|abbrev|theorem|lemma|opaque|axiom|structure|inductive|class)\b/.test(lines[i])&&!parsedLines.has(i+1))unparsedKeywordLines.push({line:i+1,text:lines[i].trim()});
  return {declarations,errors,unparsedKeywordLines,comments:lexical.commentCount,strings:lexical.stringCount,maxBlockDepth:lexical.maxBlockDepth};
}
function expectedInventory(auditSource) {
  return [...auditSource.matchAll(/\(\x60([A-Za-z0-9_'.]+),\s*\x60([A-Za-z0-9_'.]+),\s*"([^"]+)"\)/g)].map(m=>({head:m[1],owner:m[2],kind:m[3]}));
}
function compareInventory(expected, declarations) {
  const owners=new Set(expected.map(x=>x.owner));
  const actual=declarations.filter(x=>!x.private&&owners.has(x.owner)), amap=new Map(actual.map(x=>[x.head,x])), emap=new Map(expected.map(x=>[x.head,x]));
  return {
    owners:owners.size,expected_heads:expected.length,actual_heads:actual.length,
    kind_counts:actual.reduce((acc,x)=>(acc[x.kind]=(acc[x.kind]??0)+1,acc),Object.create(null)),
    missing_expected:expected.filter(x=>!amap.has(x.head)),
    unlisted_actual:actual.filter(x=>!emap.has(x.head)),
    owner_or_kind_mismatch:expected.flatMap(x=>{const a=amap.get(x.head);return a&&(a.kind!==x.kind||a.owner!==x.owner)?[{expected:x,actual:a}]:[];}),
    duplicate_public_heads:actual.filter((x,i)=>actual.findIndex(y=>y.head===x.head)<i)
  };
}

const record = JSON.parse(fs.readFileSync(new URL("./census.json", import.meta.url), "utf8"));
const root = path.resolve(process.argv[2] ?? ".");
const sha256 = s => crypto.createHash("sha256").update(s, "utf8").digest("hex");
function readPinned(root, p, hash) {
  const source = fs.readFileSync(path.join(root,p), "utf8");
  if(sha256(source)!==hash) throw new Error("Source hash differs from review pin: "+p);
  return source;
}
const declarations = [], issues = [];
for(const pin of record.sources) {
  const result = declarationCensus(pin.owner,readPinned(root,pin.path,pin.sha256));
  declarations.push(...result.declarations);
  issues.push(...result.errors.map(x=>({owner:pin.owner,...x})), ...result.unparsedKeywordLines.map(x=>({owner:pin.owner,...x})));
}
const result = {source_commit:record.source_commit,issues};
for(const pin of record.inventories) {
  result[pin.scope] = compareInventory(expectedInventory(readPinned(root,pin.path,pin.sha256)), declarations);
}
if(process.argv[3]) {
  const integrationRoot = path.resolve(process.argv[3]);
  const adapterOwner = "JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor";
  const adapter = declarationCensus(adapterOwner, readPinned(integrationRoot,adapterOwner.replaceAll(".","/")+".lean",record.integration.adapter_sha256));
  const pin = record.integration.audit;
  result.integration = compareInventory(expectedInventory(readPinned(integrationRoot,pin.path,pin.sha256)),declarations.concat(adapter.declarations));
  result.integration_issues = adapter.errors.concat(adapter.unparsedKeywordLines);
}
console.log(JSON.stringify(result,null,2));
if(issues.length || [result.primary,result.core,result.integration].filter(Boolean).some(r=>r.missing_expected.length || r.unlisted_actual.length || r.owner_or_kind_mismatch.length || r.duplicate_public_heads.length)) process.exitCode = 1;
