#!/usr/bin/env node
// Source-only reproducibility check. No Lean compilation or acceptance claim.
// Usage: node compare.mjs OLD_CHECKOUT NEW_CHECKOUT
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';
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
const lexer = stripLeanCommentsAndStrings;
function declarations(s){const c=lexer(s).text,cmd=[...c.matchAll(/^(theorem|def|variable|section|end)\b([^\n]*)/gm)];const result={};for(let k=0;k<cmd.length;k++){const m=cmd[k];if(m[1]!=="theorem"&&m[1]!=="def")continue;const name=m[2].trim().match(/^([^\s:(]+)/)[1];const start=m.index;let end=k+1<cmd.length?cmd[k+1].index:c.length;while(end>start&&/\s/.test(c[end-1]))end--;const tail=c.slice(start,end);const b=tail.match(/:=[ \t]*(?:by\b|rfl\b|\r?\n)/);if(!b)throw Error(name+" no body");const split=start+b.index;result[name]={kind:m[1],statement:s.slice(start,split).trimEnd(),body:s.slice(split,end),declaration:s.slice(start,end),start,end,headerEnd:split};}return result;}
const oldRoot = process.argv[2], newRoot = process.argv[3];
if (!oldRoot || !newRoot) throw Error('Supply old and new checkout directories');
const names = ["ComponentTest","ReferenceComponentTest","DualContinuity","LinearSlice","PhysicalPullback"];
const expected = [
  {
    "name": "ComponentTest",
    "path": "JainFirst/Unconditional/ContinuationPhysicalPhase/ComponentTest.lean",
    "old_sha256": "864d08d2bbfaf6c1954d7cafb93f20ae8c4f14e71bc462f2fba473e80d61f764",
    "new_sha256": "44c4f8c1049009d36251c0111e857a27bc68a9d23f8af98529ba77b3bfefdb11"
  },
  {
    "name": "ReferenceComponentTest",
    "path": "JainFirst/Unconditional/ContinuationPhysicalPhase/ReferenceComponentTest.lean",
    "old_sha256": "f4c15e1af795aa87b75039566516140c20805420ad75026bc8af3de971166aad",
    "new_sha256": "c01c1c9b9229e3485b3f6964a64b50847f46be947ffd47c3c64378ab53074015"
  },
  {
    "name": "DualContinuity",
    "path": "JainFirst/Unconditional/ContinuationPhysicalPhase/DualContinuity.lean",
    "old_sha256": "bd10347ffdf3663c6192276de6e4f8a624a39a4bb0330b21fcf57bcaafb616e4",
    "new_sha256": "62bc357b43d7e26e23769d31f4204fbb33c413f759a040a3d866e0dd1bc8abed"
  },
  {
    "name": "LinearSlice",
    "path": "JainFirst/Unconditional/ContinuationPhysicalPhase/LinearSlice.lean",
    "old_sha256": "9d3d40fee0a8829fe4a1c75bfff92537891cf8f75a483969ce582b3db58f95af",
    "new_sha256": "7815e8e198563cc8374c10ba1c75e21fb6f1597b3ab0fffc0d0315adf4da49e9"
  },
  {
    "name": "PhysicalPullback",
    "path": "JainFirst/Unconditional/ContinuationPhysicalPhase/PhysicalPullback.lean",
    "old_sha256": "77149dd3692dfa140b1120b8795df721fe6963f6b1df4eb8fb74597bcbc74044",
    "new_sha256": "c2c2305e29e4d64aa8ec8b6325288f5fcca56b4f78d5bb458e4eff3d95fd3120"
  }
];
const hash = s => crypto.createHash('sha256').update(s).digest('hex');
const normalize = s => stripLeanCommentsAndStrings(s).text.replace(/\s+/g, '');
function expandLiteral(s) {
 return s
 .replaceAll('literalPhaseFunctional (planes := planes a.val) K hδ (shift a) (Θ a)',
   'K.sourceFunctional (planes := planes a.val) hδ (shift a) (Θ a).symm.toContinuousLinearEquiv')
 .replaceAll('literalPhaseFunctional (planes := planes) K hδ a Θ',
   'K.sourceFunctional (planes := planes) hδ a Θ.symm.toContinuousLinearEquiv')
 .replaceAll('literalPhaseFunctional K hδ a Θ',
   'K.sourceFunctional hδ a Θ.symm.toContinuousLinearEquiv');
}
let oldCount=0, newCount=0, unchangedStatements=0, expandedStatements=0, unchangedBodies=0;
const result=[];
for (const item of expected) {
 const a=fs.readFileSync(path.join(oldRoot,item.path),'utf8');
 const b=fs.readFileSync(path.join(newRoot,item.path),'utf8');
 assert.equal(hash(a),item.old_sha256,item.name+' old source');
 assert.equal(hash(b),item.new_sha256,item.name+' new source');
 const aa=declarations(a), bb=declarations(b);
 oldCount+=Object.keys(aa).length;newCount+=Object.keys(bb).length;
 assert.deepEqual(Object.keys(aa).filter(x=>!bb[x]),[]);
 const added=Object.keys(bb).filter(x=>!aa[x]);
 assert.deepEqual(added,item.name==='ComponentTest'?['exists_normalized_componentPhaseTest']:[]);
 for (const [head,dec] of Object.entries(aa)) {
  const other=bb[head];
  const statementByteIdentical=dec.statement===other.statement;
  if(statementByteIdentical) unchangedStatements++;
  else {assert.equal(normalize(expandLiteral(dec.statement)),normalize(other.statement),head+' exact definitional expansion');expandedStatements++;}
  const bodyByteIdentical=dec.body===other.body;
  if(bodyByteIdentical)unchangedBodies++;
  else if(item.name==='ComponentTest'||item.name==='ReferenceComponentTest') {
   assert.equal(dec.body.replaceAll('JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_normalized_componentPhaseTest','exists_normalized_componentPhaseTest'),other.body,head+' callee-only proof change');
  } else assert.equal(head,'physicalPhase_pullback_of_reference_tube');
  result.push({file:item.name,head,kind:dec.kind,statementByteIdentical,bodyByteIdentical});
 }
}
assert.deepEqual([oldCount,newCount,unchangedStatements,expandedStatements,unchangedBodies],[30,31,26,4,27]);
const upstream=fs.readFileSync(path.join(oldRoot,'JainFirst/Pairwise/NativeOrdinaryPhysicalPhaseSlicesTest.lean'),'utf8');
const candidate=fs.readFileSync(path.join(newRoot,'JainFirst/Unconditional/ContinuationPhysicalPhase/ComponentTest.lean'),'utf8');
assert.equal(declarations(upstream).exists_normalized_componentPhaseTest.declaration,declarations(candidate).exists_normalized_componentPhaseTest.declaration,'full upstream normalization declaration/proof');
console.log(JSON.stringify({status:'source comparison passed; no compiler claim',oldCount,newCount,unchangedStatements,expandedStatements,unchangedBodies,result},null,2));
