/* Offline tests only. The production verifier itself uses no Node APIs. */
"use strict";
const fs=require("fs");
const parser=require("./hosted-source-parser-440d.js");
const archive=require("./root-source-archive-440d.js");
const input=JSON.parse(fs.readFileSync(0,"utf8"));
const vendor=fs.readFileSync(__dirname+"/pako_inflate.min.js","utf8");
const verify=archive.makeVerifier(vendor);
const recovered=parser.parseHostedEvidenceLogs(input.logs,input.expected);
const verified=verify(recovered,input.expected);
const count={equation57:57,coherent12:12}[input.expected.scope_preset];
function check(ok,message){if(!ok)throw new Error(message);}
check(verified.regular_members===7*count+11,"Exact preset tar count");
check(verified.metadata.strict_results.records.length===count,"All original records");
check(verified.original_texts["checkpoint.json"].text===input.checkpoint_text,"Original checkpoint bytes");
check(verified.archive_base64===recovered.archive_base64,"Original compressed bytes retained");
const negative=[];
function reject(name,operation,pattern){
  let error;try{operation();}catch(e){error=String(e.message);}
  check(error&&(!pattern||pattern.test(error)),"Negative case did not reject precisely: "+name+" "+error);
  negative.push({name,reason:error});
}
const clone=v=>JSON.parse(JSON.stringify(v));
function changeText(path,update){
  const value=clone(recovered),object=JSON.parse(value.files[path].text);
  update(object);
  const text=JSON.stringify(object,null,2)+"\n",bytes=archive.utf8Bytes(text);
  value.files[path]={text,bytes:bytes.length,sha256:archive.sha256Bytes(bytes)};
  return value;
}
const other=input.expected.scope_preset==="equation57"?"coherent12":"equation57";
reject("unknown-expected-scope",()=>verify(recovered,{...input.expected,scope_preset:"native110"}),/scope/);
reject("cross-preset-expected",()=>verify(recovered,{...input.expected,scope_preset:other}),/scope/);
reject("missing-expected-scope",()=>verify(recovered,{...input.expected,scope_preset:undefined}),/scope/);
reject("cross-preset-recovered",()=>verify({...recovered,scope_preset:other},input.expected),/scope/);
reject("cross-preset-manifest",()=>verify(changeText("consumer-manifest.json",m=>m.scope_preset=other),input.expected),/manifest provenance/);
reject("cross-preset-receiver",()=>verify(changeText("receiver-report.json",m=>m.scope_preset=other),input.expected),/receiver report/);
reject("legacy-native-count",()=>verify(changeText("receiver-report.json",m=>m.actual_gate_root_count=110),input.expected),/scope/);
reject("legacy-native-facet-count",()=>verify(changeText("receiver-report.json",m=>m.exported_owned_facet_count=54),input.expected),/scope/);
const missing=clone(recovered);
delete missing.files[Object.keys(missing.files).filter(p=>p.includes("/logs/")).sort().at(-1)];
reject("missing-selected-log",()=>verify(missing,input.expected),/text files/);
const foreign=changeText("expected-pins.json",p=>{
  const name=Object.keys(p.source_sha256).sort().at(-1);
  p.source_sha256[name+".UnreviewedReplacement"]=p.source_sha256[name];
  delete p.source_sha256[name];
});
reject("same-count-unreviewed-module",()=>verify(foreign,{...input.expected,pins_json:foreign.files["expected-pins.json"].text}),/source scope/);
for(const [name,mutation]of Object.entries(input.archive_mutations))
  reject(name,()=>verify({...recovered,...mutation},input.expected),name==="changed-last-facet"?/body SHA-256/:null);
const integerText='{"safe":9007199254740991,"unsafe":9007199254740992,"max":18446744073709551615,"negative":-9007199254740993,"literal":"18446744073709551615"}';
const lossless=archive.parseLosslessJson(integerText);
check(lossless.original_text===integerText&&lossless.value.max==="18446744073709551615"&&lossless.value.negative==="-9007199254740993","Lossless integers");
check(JSON.stringify(lossless.number_tokens)===JSON.stringify([
  {path:["safe"],token:"9007199254740991",integer:true},
  {path:["unsafe"],token:"9007199254740992",integer:true},
  {path:["max"],token:"18446744073709551615",integer:true},
  {path:["negative"],token:"-9007199254740993",integer:true}
]),"Exact numeric-token paths");
reject("duplicate-json-key",()=>archive.parseLosslessJson('{"a":1,"a":2}'),/duplicate/);
process.stdout.write(JSON.stringify({recovered,archive_result:{
  scope_preset:verified.scope_preset,regular_members:verified.regular_members,pax_headers:verified.pax_headers,
  tar_bytes:verified.tar_bytes,maximum_inflater_chunk_bytes:verified.maximum_inflater_chunk_bytes,
  original_checkpoint_bytes:verified.original_texts["checkpoint.json"].bytes,
  original_checkpoint_sha256:verified.original_texts["checkpoint.json"].sha256,
  original_checkpoint_exact:true,all_selected_body_hashes:"verified",
  exact_integer_tokens:"preserved",negative_cases:negative
}}));
