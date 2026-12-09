// Publish one exact reviewed live-catalogue mirror; no reference mutations.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {execFileSync} from "node:child_process";
const REPO = "gexahedron/unit-vector-flows-lean";
const BRANCH = "codex/continuation-class-local-constancy-20261209-577a";
const SELF = "blueprint/evidence/continuation-class-constancy-577a/sync_atomic_catalogue.mjs";
const WORKFLOW = ".github/workflows/continuation-catalogue-publisher-577a.yml";
const SOURCE = "882162860f0228ff481d764d82603b4e04aa02b3";
const TARGET = "transverse-test-image--continuation-class-local-constancy";
const CATALOGUE = "blueprint/atomic/catalogue.json";
const MILESTONES = "blueprint/milestones.json";
const ORIGINAL = "blueprint/evidence/continuation-class-constancy-577a/original-action.json";
const PINS = {
  "blueprint/atomic/catalogue.json": {
    "sha256": "e3621d7453bb03e659e43a4560cb7bf8ebea79a24ed8c557a7fae1ee9cabd6e2",
    "git_blob_sha1": "7db0893b535cd57be65a9880767890f1cf495f65",
    "bytes": 3080718
  },
  "blueprint/milestones.json": {
    "sha256": "97a1f8469d745ad0c057977e4556ec0f2a5f40d2cd569d8dc01cd21a7d54cc4b",
    "git_blob_sha1": "f01eb6652c9478fe05a342df0002c35ffdfd7d62",
    "bytes": 1982194
  },
  "blueprint/evidence/continuation-class-constancy-577a/original-action.json": {
    "bytes": 1328,
    "sha256": "b7e2647ad3f8b85ecb1687424a292111375a11a5a005d1141d1dd4812508da2b",
    "git_blob_sha1": "f904672556ee67eee97c535f799f79d5cdaaa29c"
  }
};
const OUTPUT = {
  "sha256": "12f0b1ceac051c4d97f1b5454940813c5cb7717b0fd84679539c252ce2240349",
  "git_blob_sha1": "698f6d317201df128f6ebcd06a6767b523bfeb21",
  "bytes": 3082171
};
const require = (ok, why) => { if (!ok) throw Error(why); };
const sha = b => crypto.createHash("sha256").update(b).digest("hex");
const blob = b => crypto.createHash("sha1").update(Buffer.from("blob " + b.length + "\0")).update(b).digest("hex");
const git = (cwd,...args) => execFileSync("git", args, {cwd, maxBuffer:8*1024*1024});
const root = process.cwd(), frozen = path.join(root,".catalogue-frozen-577a");
const head = git(root,"rev-parse","HEAD").toString().trim();
const expectedEnv = {GITHUB_ACTIONS:"true",GITHUB_REPOSITORY:REPO,GITHUB_EVENT_NAME:"push",
 GITHUB_REF:"refs/heads/"+BRANCH,GITHUB_SHA:head,GITHUB_WORKFLOW_SHA:head,
 GITHUB_WORKFLOW_REF:REPO+"/"+WORKFLOW+"@refs/heads/"+BRANCH};
require(Object.entries(expectedEnv).every(([k,v])=>process.env[k]===v),"Publisher source guard");
require(git(frozen,"rev-parse","HEAD").toString().trim()===SOURCE,"Frozen input commit");
const controls = {};
for (const p of [SELF,WORKFLOW]) {
 const full=path.join(root,p);
 require(fs.lstatSync(full).isFile(),"Regular control file");
 const b=fs.readFileSync(full);
 require(b.equals(git(root,"show",head+":"+p)),"Control differs from exact HEAD: "+p);
 controls[p]={bytes:b.length,sha256:sha(b),git_blob_sha1:blob(b)};
}
function readInput(p) {
 const full=path.join(frozen,p), pin=PINS[p];
 require(fs.lstatSync(full).isFile(),"Regular input file");
 const tree=git(frozen,"ls-tree","-z","HEAD","--",p).toString();
 require(tree==="100644 blob "+pin.git_blob_sha1+"\t"+p+"\0","Frozen mode/blob mismatch: "+p);
 const b=fs.readFileSync(full);
 require(b.length===pin.bytes && b.length<=4*1024*1024 && sha(b)===pin.sha256 && blob(b)===pin.git_blob_sha1,"Frozen input bytes: "+p);
 const text=new TextDecoder("utf-8",{fatal:true}).decode(b);
 require(Buffer.from(text,"utf8").equals(b),"Complete UTF-8 roundtrip: "+p);
 return text;
}
const texts=Object.fromEntries(Object.keys(PINS).map(p=>[p,readInput(p)]));
const cat=JSON.parse(texts[CATALOGUE]), milestones=JSON.parse(texts[MILESTONES]), original=JSON.parse(texts[ORIGINAL]);
require(JSON.stringify(cat,null,2)+"\n"===texts[CATALOGUE],"Original catalogue formatting");
require(cat.nodes.length===1293 && milestones.nodes.length===791,"Frozen node counts");
require(new Set(cat.nodes.map(n=>n.id)).size===1293 && new Set(milestones.nodes.map(n=>n.id)).size===791,"Unique node IDs");
const index=cat.nodes.findIndex(n=>n.id===TARGET);
require(index===860,"Unique target position");
const old=cat.nodes[index], current=milestones.nodes.find(n=>n.id===TARGET);
require(JSON.stringify(old)===JSON.stringify(original),"Original action mirror differs");
require(old.status==="open" && current.status==="proved","Exact accepted status transition");
const invariant=n=>Object.fromEntries(Object.entries(n).filter(([k])=>!["status","needs","files","evidence"].includes(k)));
require(JSON.stringify(invariant(old))===JSON.stringify(invariant(current)),"Statement/assumptions or invariant fields changed");
const beforeNodes=cat.nodes.map(n=>JSON.stringify(n)), beforeEvidence=JSON.stringify(cat.sourceEvidence);
const mismatches=milestones.nodes.filter(n=>JSON.stringify(cat.nodes.find(c=>c.id===n.id))!==JSON.stringify(n));
require(mismatches.length===1 && mismatches[0].id===TARGET,"Only the reviewed target may mismatch");
cat.nodes[index]=current;
require(cat.nodes.every((n,i)=>i===index||JSON.stringify(n)===beforeNodes[i]),"Peer catalogue changed");
require(JSON.stringify(cat.sourceEvidence)===beforeEvidence,"Preserved source evidence changed");
require(milestones.nodes.every(n=>JSON.stringify(cat.nodes.find(c=>c.id===n.id))===JSON.stringify(n)),"Live catalogue mismatch remains");
const outputText=JSON.stringify(cat,null,2)+"\n", output=Buffer.from(outputText,"utf8");
const segment=n=>JSON.stringify(n,null,2).split("\n").map(l=>"    "+l).join("\n");
const oldSegment=segment(old), newSegment=segment(current);
require(texts[CATALOGUE].split(oldSegment).length===2 && outputText.split(newSegment).length===2 &&
 outputText.replace(newSegment,oldSegment)===texts[CATALOGUE],"Bytes outside target object changed");
require(output.length===OUTPUT.bytes && output.length<=4*1024*1024 && sha(output)===OUTPUT.sha256 && blob(output)===OUTPUT.git_blob_sha1,"Output differs from independently reproduced exact bytes");
for(const p of Object.keys(PINS))require(readInput(p)===texts[p],"Input changed during preparation");
for(const [p,v] of Object.entries(controls)){const b=fs.readFileSync(path.join(root,p));require(sha(b)===v.sha256&&blob(b)===v.git_blob_sha1,"Control changed before publication");}
const receipt={schema:"continuation-class-live-catalogue-publication-577a/v1",
 purpose:"Synchronize only the already accepted action in the builder-required current catalogue.",
 source_commit:SOURCE,publisher_source_commit:head,run_id:Number(process.env.GITHUB_RUN_ID),attempt:Number(process.env.GITHUB_RUN_ATTEMPT),
 action:TARGET,inputs:PINS,controls,output:{path:CATALOGUE,...OUTPUT,returned_git_blob_sha1:"0".repeat(40)},
 checks:{all_791_live_records_match:true,other_1292_records_preserved:true,source_evidence_preserved:true,
 exact_bytes_outside_target_preserved:true,original_statement_and_assumptions_preserved:true,
 normal_builder_unchanged:true,lean_sources_unchanged:true,original_accepted_evidence_unchanged:true},
 operations:{unreferenced_git_blobs_created:1,trees_created:0,commits_created:0,refs_changed:0,status_updates:0}};
require(Buffer.byteLength(JSON.stringify(receipt,null,2)+"\n")<65536,"Complete receipt bound");
require(process.env.GH_TOKEN,"GitHub token missing");
const response=await fetch("https://api.github.com/repos/"+REPO+"/git/blobs",{
 method:"POST",redirect:"error",headers:{Authorization:"Bearer "+process.env.GH_TOKEN,Accept:"application/vnd.github+json","Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"},
 body:JSON.stringify({encoding:"utf-8",content:outputText})});
require(response.ok,"Git blob POST status "+response.status);
const result=await response.json();
require(result.sha===OUTPUT.git_blob_sha1,"Returned Git identity differs");
receipt.output.returned_git_blob_sha1=result.sha;
const receiptText=JSON.stringify(receipt,null,2)+"\n";
fs.mkdirSync(".catalogue-publication-577a",{recursive:false});
fs.writeFileSync(".catalogue-publication-577a/receipt.json",receiptText);
console.log("CONTINUATION_CATALOGUE_BLOB_577A "+JSON.stringify(receipt));
console.log("CONTINUATION_CATALOGUE_RECEIPT_577A "+JSON.stringify({bytes:Buffer.byteLength(receiptText),sha256:sha(Buffer.from(receiptText))}));
