#!/usr/bin/env node
// Reproduce the pinned source census without invoking Lean or modifying either checkout.
// Usage: node lexical-census.mjs PHASE_SOURCE_ROOT ADAPTER_SOURCE_ROOT
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const phaseRoot=process.argv[2],adapterRoot=process.argv[3]??phaseRoot;
if(!phaseRoot)throw new Error("Provide the exact phase and adapter source roots.");
const record=JSON.parse(fs.readFileSync(new URL("./census.json",import.meta.url),"utf8"));
const corrected=JSON.parse(fs.readFileSync(new URL("./corrected-audit-inventories.json",import.meta.url),"utf8"));
const digest=(s)=>crypto.createHash("sha256").update(s,"utf8").digest("hex");
const gitBlob=(s)=>crypto.createHash("sha1").update("blob "+Buffer.byteLength(s,"utf8")+"\0").update(s,"utf8").digest("hex");
function readPinned(root,row){
 const source=fs.readFileSync(path.join(root,row.path),"utf8");
 if(digest(source)!==row.sha256||gitBlob(source)!==row.blob)throw new Error("Source hash mismatch: "+row.path);
 return source;
}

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
  const lexical=stripLeanCommentsAndStrings(source), stack=[], declarations=[], instances=[], instanceAttributes=[], errors=[], parsedLines=new Set();
  const lines=lexical.text.split("\n");
  const namedInstanceKinds = {
    "JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedGroup": "definition",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedSpace": "definition",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityFeatureNormedSpace": "definition"
  };
  function skipPriority(t) {
    t=t.trimStart();
    while(t.startsWith("(")) {
      let depth=0,end=-1;
      for(let k=0;k<t.length;k++){if(t[k]==="(")depth++;else if(t[k]===")"&&--depth===0){end=k+1;break;}}
      if(end<0)break;
      const clause=t.slice(0,end);
      if(!/^\(\s*priority\s*:=/.test(clause))break;
      t=t.slice(end).trimStart();
    }
    return t;
  }
  for(let i=0;i<lines.length;i++){
    const line=lines[i],m=line.match(/^\s*(?:(?:@\[[^\]]*\]|private|protected|noncomputable|public|unsafe|partial|nonrec|local|scoped)\s+)*(namespace|section|end|def|abbrev|theorem|lemma|opaque|axiom|structure|inductive|class|instance)\b(.*)$/);
    if(!m){
      if(/^\s*attribute\s+\[[^\]]*\binstance\b/.test(line))instanceAttributes.push({line:i+1,text:source.split("\n")[i]});
      continue;
    }
    parsedLines.add(i+1);
    const kind=m[1];
    let tail=m[2];
    if(kind==="instance")tail=skipPriority(tail);
    const name=tail.match(/^\s*([^\s:(\[{=]+)/)?.[1]??"";
    if(kind==="namespace"||kind==="section"){stack.push({kind,name,line:i+1});continue;}
    if(kind==="end"){
      const top=stack.pop();
      if(!top)errors.push({line:i+1,issue:"Unmatched end"});
      else if(name&&name!==top.name)errors.push({line:i+1,issue:"End label mismatch",expected:top.name,actual:name});
      continue;
    }
    const ns=stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
    const head=name.startsWith("_root_.")?name.slice(7):[ns,name].filter(Boolean).join(".");
    const isPrivate=/\bprivate\b/.test(line);
    if(kind==="instance"){
      const entry={owner,line:i+1,explicit_name:name||null,head:name?head:null,local:/\blocal\b/.test(line),private:isPrivate,text:source.split("\n")[i]};
      instances.push(entry);
      if(!name)continue;
      if(!namedInstanceKinds[head]){errors.push({line:i+1,issue:"Named instance requires explicit semantic kind review",head});continue;}
    }
    if(!name){errors.push({line:i+1,issue:"Declaration requires a name",kind});continue;}
    const auditKind=kind==="instance"?namedInstanceKinds[head]:["theorem","lemma"].includes(kind)?"theorem":["structure","inductive","class"].includes(kind)?"inductive":["def","abbrev","opaque"].includes(kind)?"definition":kind;
    declarations.push({head,owner,kind:auditKind,syntax_kind:kind,line:i+1,private:isPrivate,generated:false});
    if(kind==="structure"||kind==="class")declarations.push({head:head+".mk",owner,kind:"constructor",syntax_kind:"structure-generated-constructor",line:i+1,private:isPrivate,generated:true});
  }
  for(const scope of stack)if(scope.kind==="namespace"||scope.name)errors.push({line:scope.line,issue:"Unclosed named scope",scope});
  const unparsedKeywordLines=[];
  for(let i=0;i<lines.length;i++){
    if(/\b(?:def|abbrev|theorem|lemma|opaque|axiom|structure|inductive|class|instance)\b/.test(lines[i])&&!parsedLines.has(i+1)&&!instanceAttributes.some(x=>x.line===i+1))unparsedKeywordLines.push({line:i+1,text:lines[i].trim()});
  }
  return {declarations,instances,instanceAttributes,errors,unparsedKeywordLines,comments:lexical.commentCount,strings:lexical.stringCount,maxBlockDepth:lexical.maxBlockDepth};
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

const primary=[],adapter=[],instanceRows=[],errors=[],unparsed=[];
for(const row of record.sources){
 const isAdapter=row.owner.endsWith(".EquationPredecessor");
 const source=readPinned(isAdapter?adapterRoot:phaseRoot,row);
 const result=declarationCensus(row.owner,source);
 (isAdapter?adapter:primary).push(...result.declarations);
 instanceRows.push(...result.instances);
 errors.push(...result.errors.map(x=>({owner:row.owner,...x})));
 unparsed.push(...result.unparsedKeywordLines.map(x=>({owner:row.owner,...x})));
}
const primaryAudit=readPinned(phaseRoot,record.baselines.primary_audit);
const integrationAudit=readPinned(adapterRoot,record.baselines.integration_audit);
const rows=(x)=>x.public_heads.map(r=>({head:r.name,owner:r.module,kind:r.kind}));
const results={
 before_primary:compareInventory(expectedInventory(primaryAudit),primary),
 before_integration:compareInventory(expectedInventory(integrationAudit),[...primary,...adapter]),
 corrected_primary:compareInventory(rows(corrected.primary),primary),
 corrected_integration:compareInventory(rows(corrected.integration),[...primary,...adapter]),
 instances:instanceRows.length,named_instances:instanceRows.filter(x=>x.explicit_name).length,
 errors,unparsed
};
for(const key of ["corrected_primary","corrected_integration"]){
 const r=results[key];
 if(r.missing_expected.length||r.unlisted_actual.length||r.owner_or_kind_mismatch.length||r.duplicate_public_heads.length)throw new Error("Corrected census mismatch: "+key);
}
if(errors.length||unparsed.length)throw new Error("Incomplete lexical scan.");
if(results.corrected_primary.actual_heads!==257||results.corrected_integration.actual_heads!==263||results.instances!==23||results.named_instances!==3)throw new Error("Unexpected census counts.");
console.log(JSON.stringify(results,null,2));
