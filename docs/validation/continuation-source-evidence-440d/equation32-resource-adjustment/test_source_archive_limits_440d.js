/* Offline resource-bound tests only; production verifier remains pure V8. */
"use strict";
const fs=require("fs");
const parser=require("./hosted-source-parser-440d.js");
const archive=require("./root-source-archive-440d.js");
const input=JSON.parse(fs.readFileSync(0,"utf8"));
const verify=archive.makeVerifier(fs.readFileSync(__dirname+"/pako_inflate.min.js","utf8"));
const original=fs.readFileSync(input.archive_path);
const MIB=1024*1024;
function check(ok,message){if(!ok)throw new Error(message);}
const negative=[];
function reject(name,operation,pattern){
  let error;try{operation();}catch(e){error=String(e.message);}
  check(error&&pattern.test(error),"Missing exact rejection "+name+": "+error);
  negative.push({name,reason:error});
}
check(original.length>16*MIB&&original.length<=32*MIB,"Actual compressed fixture must cross 16 MiB");
if(input.scope_preset==="equation57"){
  const recovered=parser.parseHostedEvidenceLogs(input.logs,input.expected);
  const verified=verify(recovered,input.expected);
  check(Buffer.from(recovered.archive_base64,"base64").equals(original),"Original compressed bytes retained");
  check(verified.archive_base64===recovered.archive_base64,"Root retained original archive");
  check(verified.regular_members===410&&verified.metadata.strict_results.records.length===57,"Complete Equation57 membership");
  check(verified.members.filter(m=>m.path.includes("/strict/")).length===342,"All342 facets");
  check(verified.members.filter(m=>m.path.includes("/logs/")).length===57,"All57 logs");
  check(verified.original_texts["checkpoint.json"].text===input.checkpoint_text,"Original checkpoint exact");
  check(JSON.stringify(verified.members.find(m=>m.path===input.large_facet.path))===JSON.stringify(input.large_facet),"Original large facet bytes/hash");
  reject("root-equation-above-32MiB",()=>verify({...recovered,archive_bytes:32*MIB+1},input.expected),/compressed archive bounds/);
  reject("decoder-retained-16MiB-default",()=>archive.decodeBase64(recovered.archive_base64),/Decoded archive bound exceeded/);
  reject("decoder-unknown-limit",()=>archive.decodeBase64("AA==",24*MIB),/Unknown archive byte limit/);
  process.stdout.write(JSON.stringify({actual_helper_parser_root_roundtrip:"passed",
    all57_logs_and342_facets:"verified",regular_members:verified.regular_members,
    archive_bytes:verified.archive_bytes,tar_bytes:verified.tar_bytes,
    original_checkpoint_exact:true,original_large_facet_exact:true,
    maximum_inflater_chunk_bytes:verified.maximum_inflater_chunk_bytes,negative_cases:negative}));
}else{
  check(input.scope_preset==="coherent12","Closed test scope");
  reject("parser-coherent-above-16MiB",()=>parser.parseHostedEvidenceLogs(input.logs,input.expected),/Decoded archive bound exceeded/);
  reject("root-coherent-above-16MiB",()=>verify(input.test_only_direct_recovered,input.expected),/compressed archive bounds/);
  process.stdout.write(JSON.stringify({actual_helper_limit:"rejected-before-ready",
    synthetic_overlimit_parser_and_root:"both-rejected",negative_cases:negative}));
}
