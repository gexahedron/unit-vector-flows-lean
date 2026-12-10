#!/usr/bin/env node
"use strict";
// Independent display utility. Its output never grants mathematical acceptance.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const parseJsonLossless = function parseJsonLossless(s) {
  let i=0;
  const white=()=>{while(i<s.length&&/[\t\n\r ]/.test(s[i]))i++;};
  function string(){
    if(s[i]!=='"')throw Error("Expected JSON string");
    const start=i++;
    while(i<s.length){
      if(s[i]==="\\"){i+=2;continue;}
      if(s[i]==='"'){i++;return JSON.parse(s.slice(start,i));}
      i++;
    }
    throw Error("Unterminated JSON string");
  }
  function value(){
    white();const c=s[i];
    if(c==='"')return string();
    if(c==="{"){
      i++;white();const out=Object.create(null),keys=new Set();
      if(s[i]==="}"){i++;return out;}
      while(true){white();const k=string();if(keys.has(k))throw Error("Duplicate JSON key "+k);keys.add(k);white();if(s[i++]!==":")throw Error("Missing JSON colon");out[k]=value();white();const end=s[i++];if(end==="}")return out;if(end!==",")throw Error("Invalid JSON object");}
    }
    if(c==="["){
      i++;white();const out=[];if(s[i]==="]"){i++;return out;}
      while(true){out.push(value());white();const end=s[i++];if(end==="]")return out;if(end!==",")throw Error("Invalid JSON array");}
    }
    for(const [t,v] of [["true",true],["false",false],["null",null]])if(s.slice(i,i+t.length)===t){i+=t.length;return v;}
    const m=/^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(s.slice(i));
    if(!m)throw Error("Invalid JSON value");const token=m[0];i+=token.length;
    const n=Number(token);if(!Number.isFinite(n))throw Error("Nonfinite JSON number");
    return /^-?[0-9]+$/.test(token)&&!Number.isSafeInteger(n)?token:n;
  }
  const out=value();white();if(i!==s.length)throw Error("Trailing JSON bytes");return out;
};
const compressExpressions = function compressExpressions(records) {
  const marker=/\[\[!S([0-9]+)!\]\]/g;
  const nodes=[], intern=new Map();
  function make(parts,group){
    const key=(group?"g":"r")+JSON.stringify(parts);
    let id=intern.get(key);
    if(id===undefined){
      let len=group?2:0;
      for(const p of parts)len+=typeof p==="number"?nodes[p].length:p.length;
      id=nodes.length;nodes.push({parts,group,length:len,frequency:0});intern.set(key,id);
    }
    nodes[id].frequency++;return id;
  }
  function parse(s) {
    if(/\[\[!S[0-9]+!\]\]/.test(s))throw Error("Reserved marker in original expression");
    const stack=[{parts:[],start:0}];
    for(let i=0;i<s.length;i++){
      const c=s[i],f=stack[stack.length-1];
      if(c==="("){
        if(i>f.start)f.parts.push(s.slice(f.start,i));
        stack.push({parts:[],start:i+1});
      }else if(c===")"){
        if(stack.length===1)throw Error("Unbalanced expression parenthesis");
        if(i>f.start)f.parts.push(s.slice(f.start,i));
        const id=make(f.parts,true);stack.pop();const p=stack[stack.length-1];p.parts.push(id);p.start=i+1;
      }
    }
    if(stack.length!==1)throw Error("Unbalanced expression parenthesis");
    const f=stack[0];if(f.start<s.length)f.parts.push(s.slice(f.start));return make(f.parts,false);
  }
  const roots=records.map(r=>({...r,id:parse(r.value)}));
  const candidates=nodes.map((x,id)=>({id,...x})).filter(x=>x.group&&x.frequency>=3&&x.length>=180).sort((a,b)=>a.length-b.length||a.id-b.id);
  const aliasOf=new Map(candidates.map((n,i)=>[n.id,i]));
  function render(id,bypass=false){
    if(!bypass&&aliasOf.has(id))return "[[!S"+aliasOf.get(id)+"!]]";
    const n=nodes[id];return (n.group?"(":"")+n.parts.map(p=>typeof p==="number"?render(p):p).join("")+(n.group?")":"");
  }
  const aliases=candidates.map((n,i)=>({alias:"S"+i,text:render(n.id,true),raw_chars:n.length,occurrences:n.frequency}));
  const defs=aliases.map(x=>x.text);
  function expand(text){
    const chunks=[],stack=[text];let steps=0;
    while(stack.length){let s=stack.pop();marker.lastIndex=0;const m=marker.exec(s);if(!m){chunks.push(s);continue;}if(++steps>10000000)throw Error("Alias expansion exceeds review budget");chunks.push(s.slice(0,m.index));const n=Number(m[1]);if(n>=defs.length)throw Error("Unknown alias");stack.push(s.slice(m.index+m[0].length));stack.push(defs[n]);}
    return chunks.join("");
  }
  const expressions=roots.map(r=>{
    const rendered=render(r.id,true),expanded=expand(rendered);
    if(expanded!==r.value)throw Error("Lossless expression comparison failed for "+r.name+" "+r.field);
    return {name:r.name,field:r.field,full_chars:r.value.length,text:rendered};
  });
  return {method:"exact repeated-parenthesized-substring aliases; original strings reconstruct exactly; no Lean rewriting or inference",verified_reconstructions:expressions.length,aliases,expressions,stats:{raw_chars:records.reduce((n,r)=>n+r.value.length,0),rendered_chars:expressions.reduce((n,r)=>n+r.text.length,0),alias_chars:aliases.reduce((n,r)=>n+r.text.length,0),alias_count:aliases.length,interned_nodes:nodes.length}};
};
const expected = [
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.NativeFibre",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.FixedStateZeros",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.FixedRegionalZeros",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.FixedRegionalNative",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.fixedParameterZeroHomeomorph",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.fixedParameterZeroHomeomorph_readout",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.fixedRegionalZeros_isOpen",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.fixedRegionalNative_isOpen",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.exists_native_realCoordinate",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.RealCoordinate",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeMap",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Curve",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.HasRetainedIndexOneMap",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Curve",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.IndexOneFibre",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Curve",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.exists_realCoordinate_of_retainedIndexOne",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Curve",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeRay_isOpenEmbedding",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Curve",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.indexOneRay",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Curve",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.indexOneRay_isOpenEmbedding",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Curve",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.indexOneRay_localFullness",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Curve",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.indexOneRay_openInterval",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Curve",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeStripTopology",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeStrip_map_injective",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeStripMap",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeStripMapHomeomorph",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeStripMapHomeomorph_apply",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeStripSubfibreHomeomorph",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeStripRay_isOpenEmbedding",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.NativeRecovery",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.nativeStripRay_openInterval",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.NativeRecovery",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.retainedRecoveryRay",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Recovery",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.retainedRecoveryRay_readout",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Recovery",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.retainedCorrections_localFullness",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Recovery",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.retainedCorrections_isOpenEmbedding",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Recovery",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.FixedFibreLocalFullness",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Paper",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.fixedFibre_localFullness",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Paper",
    "kind": "theorem"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.PaperLocalFullness",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Paper",
    "kind": "definition"
  },
  {
    "name": "JainFirst.Unconditional.ContinuationLocalFullness.paper_localFullness",
    "module": "JainFirst.Unconditional.ContinuationLocalFullness.Paper",
    "kind": "theorem"
  }
];
const proof = "8aae6fe5829cafb925b5882268572ce5dbfa2054";
function requireThat(ok,msg) { if (!ok) throw Error(msg); }
function sha(x) { return crypto.createHash("sha256").update(x).digest("hex"); }
function encoded(x) { return JSON.stringify(x,null,2)+"\n"; }
const [auditPath,outdir] = process.argv.slice(2);
requireThat(auditPath && outdir && process.argv.length===4,"Usage: review_actual_audit.js audit.log output-directory");
const raw = fs.readFileSync(auditPath);
const text = raw.toString("utf8");
requireThat(Buffer.from(text,"utf8").equals(raw),"Audit is not exact UTF-8");
const groups={PUBLIC:[],CONTRACT:[],AXIOMS:[],ORIGIN:[]};
for(const line of text.split(/\r?\n/)){
 const m=/CONTINUATION_LOCAL_FULLNESS_(PUBLIC|CONTRACT|AXIOMS|ORIGIN) (\{.*\})$/.exec(line);
 if(m)groups[m[1]].push(parseJsonLossless(m[2]));
 else requireThat(!line.includes("CONTINUATION_LOCAL_FULLNESS_"),"Malformed structured Audit record");
}
const req=new Map(expected.map(x=>[x.name,x]));
function unique(rows,field){
 const m=new Map();
 for(const r of rows){requireThat(!m.has(r[field]),"Duplicate "+field+": "+r[field]);m.set(r[field],r);}
 return m;
}
const publicRows=unique(groups.PUBLIC,"name"),bodyRows=unique(groups.CONTRACT,"name"),axiomRows=unique(groups.AXIOMS,"name"),origins=unique(groups.ORIGIN,"module");
requireThat(publicRows.size===34 && bodyRows.size===16 && origins.size===7,"Incomplete required expression/owner inventory");
const owners=[...new Set(expected.map(x=>x.module))].sort();
requireThat(JSON.stringify([...origins.keys()].sort())===JSON.stringify(owners),"Wrong owner inventory");
const rendered=[],fingerprints=[];
for(const r of expected){
 const t=publicRows.get(r.name),a=axiomRows.get(r.name);
 requireThat(t && t.module===r.module && t.kind===r.kind && typeof t.type==="string" && !t.type.includes("⋯"),"Public type/origin mismatch: "+r.name);
 requireThat(a && a.module===r.module && a.kind===r.kind && a.required_kind===r.kind && a.required_public===true && a.private===false,"Actual exported kind/origin mismatch: "+r.name);
 rendered.push({name:r.name,field:"type",value:t.type});
 const row={...r,type_fingerprint_decimal:String(t.type_fingerprint),type_sha256:sha(Buffer.from(t.type,"utf8")),type_bytes:Buffer.byteLength(t.type)};
 if(r.kind==="definition"){
  const b=bodyRows.get(r.name);
  requireThat(b && b.module===r.module && typeof b.body==="string" && !b.body.includes("⋯"),"Definition body mismatch: "+r.name);
  rendered.push({name:r.name,field:"body",value:b.body});
  Object.assign(row,{body_fingerprint_decimal:String(b.body_fingerprint),body_sha256:sha(Buffer.from(b.body,"utf8")),body_bytes:Buffer.byteLength(b.body)});
 } else requireThat(!bodyRows.has(r.name),"Unexpected theorem definition body");
 fingerprints.push(row);
}
const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
for(const r of axiomRows.values()){
 requireThat(owners.includes(r.module) && Array.isArray(r.axioms) && r.axioms.every(x=>allowed.has(x)),"Unexpected originating owner/recursive axiom");
 requireThat(r.required_public===req.has(r.name),"Wrong required-public marker");
}
for(const [owner,o]of origins){
 const rows=groups.AXIOMS.filter(r=>r.module===owner),wanted=expected.filter(r=>r.module===owner);
 const obs=[...new Set(rows.flatMap(r=>r.axioms))].sort();
 requireThat(o.declarations===rows.length && o.private===rows.filter(r=>r.private).length && o.required_public===wanted.length &&
  o.required_theorems===wanted.filter(r=>r.kind==="theorem").length && o.required_definitions===wanted.filter(r=>r.kind==="definition").length &&
  o.required_inductives===0 && JSON.stringify([...o.distinct_axioms].sort())===JSON.stringify(obs),"Owner census mismatch: "+owner);
}
const compressed=compressExpressions(rendered);
requireThat(compressed.verified_reconstructions===50,"Incomplete lossless expression reconstruction");
fs.mkdirSync(outdir,{recursive:false});
fs.mkdirSync(path.join(outdir,"expressions"));
const aliases=encoded(compressed.aliases);
fs.writeFileSync(path.join(outdir,"aliases.json"),aliases);
const views=[];
for(const r of compressed.expressions){
 const filename=r.name.split(".").at(-1)+"."+r.field+".txt";
 fs.writeFileSync(path.join(outdir,"expressions",filename),r.text+"\n");
 views.push({name:r.name,field:r.field,filename:"expressions/"+filename,full_chars:r.full_chars,display_sha256:sha(Buffer.from(r.text+"\n"))});
}
const report={schema:"continuation-local-fullness-lossless-actual-expression-display/v1",proof_source:proof,
 audit_path:auditPath,audit_log_sha256:sha(raw),audit_log_bytes:raw.length,
 required_public_types:34,required_definition_bodies:16,implementation_owners:7,
 originating_declarations:axiomRows.size,private_declarations:groups.AXIOMS.filter(r=>r.private).length,
 method:compressed.method,verified_reconstructions:compressed.verified_reconstructions,
 aliases_sha256:sha(Buffer.from(aliases)),compression:compressed.stats,renderings:fingerprints,views,
 origins:groups.ORIGIN,acceptance:"NONE; structural/byte preservation and standard-axiom inventory only. Independent original-contract semantic reading remains required."};
fs.writeFileSync(path.join(outdir,"display-review.json"),encoded(report));
fs.writeFileSync(path.join(outdir,"axioms.json"),encoded(groups.AXIOMS));
console.log(JSON.stringify({output:outdir,audit_sha256:report.audit_log_sha256,counts:{types:34,bodies:16,owners:7,originating:axiomRows.size,private:report.private_declarations},compression:compressed.stats,acceptance:"none"},null,2));
