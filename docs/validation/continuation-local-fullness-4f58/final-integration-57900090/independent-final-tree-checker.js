// Independent bounded tree review. Pure read-only functions; no remote mutations or builds.

async function compareOverlayTrees(baseSha, finalSha, entries, getTree, treeHash) {
 const trie={children:{}}, seen=new Set();
 for(const e of entries){
  if(seen.has(e.path)||e.mode!=="100644"||e.type!=="blob"||!(/^[0-9a-f]{40}$/).test(e.sha))throw Error("Invalid overlay identity "+e.path);
  seen.add(e.path);const parts=e.path.split("/");if(parts.some(x=>!x||x==="."||x===".."))throw Error("Invalid overlay path");
  let n=trie;for(let i=0;i<parts.length;i++){if(n.entry)throw Error("Overlay file/directory collision");n.children[parts[i]]??={children:{}};n=n.children[parts[i]];if(i===parts.length-1){if(Object.keys(n.children).length||n.entry)throw Error("Overlay path collision");n.entry=e;}}
 }
 const report={modified:[],added:[],reused:[],preservedAtVisitedTrees:0,preservedSubtreeRoots:[],visitedTrees:[]};
 const tuple=e=>JSON.stringify([e.mode,e.type,e.sha]);
 async function visit(baseId,actualId,node,prefix){
  const b=baseId?await getTree(baseId):{tree:[]};const a=await getTree(actualId);
  const bm=new Map(b.tree.map(e=>[e.path,e])),am=new Map(a.tree.map(e=>[e.path,e]));
  const expected=new Map(bm);
  for(const [name,next] of Object.entries(node.children)){
   const old=bm.get(name),got=am.get(name),path=prefix+name;
   if(!got)throw Error("Missing final overlay path "+path);
   if(next.entry){
    if(old&&old.type==="tree")throw Error("Overlay would replace an existing directory "+path);
    const wanted={path:name,mode:next.entry.mode,type:next.entry.type,sha:next.entry.sha};
    if(tuple(got)!==tuple(wanted))throw Error("Wrong final overlay tuple "+path);
    expected.set(name,wanted);
    (old?(tuple(old)===tuple(wanted)?report.reused:report.modified):report.added).push(path);
   }else{
    if((old&&(old.type!=="tree"||old.mode!=="040000"))||got.type!=="tree"||got.mode!=="040000")throw Error("Invalid directory tuple "+path);
    const child=await visit(old?.sha??null,got.sha,next,path+"/");
    expected.set(name,{path:name,mode:"040000",type:"tree",sha:child});
   }
  }
  if(expected.size!==am.size)throw Error("Unexpected final tree entry count at "+prefix);
  for(const [name,wanted] of expected){
   const got=am.get(name);
   if(!got||tuple(wanted)!==tuple(got))throw Error("Unapproved tree change "+prefix+name);
   if(!node.children[name]){
    report.preservedAtVisitedTrees++;
    if(wanted.type==="tree")report.preservedSubtreeRoots.push({path:prefix+name,sha:wanted.sha});
   }
  }
  const computed=treeHash([...expected.values()]);
  if(computed!==actualId)throw Error("Final tree hash mismatch at "+prefix);
  report.visitedTrees.push({path:prefix||"/",baseTree:baseId,finalTree:actualId,entries:a.tree.length});
  return computed;
 }
 report.expectedFinalTree=await visit(baseSha,finalSha,trie,"");
 for(const key of ["modified","added","reused"])report[key].sort();
 return report;
}

const CURRENT_BASE_COMMIT = "57900090806fc390bb84298dbe5ea437a659ea89";
const CURRENT_BASE_TREE = "0afc7522e989ff6df0c8682d250a37bccab09aa9";
const ACCEPTED_OUTPUT_BASE_COMMIT = "82ac107abaf37ef4eb8740863f12d5bd90cf1bfd";
const COMPATIBILITY_REVIEW_SHA256 = "fe9d7f9b0cca8ff32d3733c3ab7631dfb7b397e9a0937d8789be7d832e253fc7";
const OWNED_VALIDATION_PREFIX = "docs/validation/continuation-local-fullness-4f58/";
const HISTORY_PATH = "blueprint/atomic/history/continuation-local-fullness-4f58-before.json";
const EXISTING_METADATA_PATHS = [
 "blueprint/milestones.json",
 "blueprint/atomic/catalogue.json",
 "blueprint/atomic/manifest.json",
 "blueprint/evidence/complete-source-audit.json",
 "blueprint/README.md",
 "blueprint/index.html",
 "blueprint/dependency_graph.svg"
];
const TEMPORARY_CONTROLLER_PATHS = [
 "tools/lean/reconstruct_reviewed_metadata_4f58.py",
 "tools/lean/publish_reconstructed_metadata_4f58.py",
 ".github/workflows/continuation-local-fullness-reconstruction-4f58.yml"
];
function checkedTuple(entry) {
 if(!entry || typeof entry.path!=="string" ||
    entry.path.split("/").some(p=>!p||p==="."||p==="..") ||
    entry.mode!=="100644" || entry.type!=="blob" ||
    !/^[0-9a-f]{40}$/.test(entry.sha))
  throw Error("Invalid explicit overlay tuple");
 return {path:entry.path,mode:entry.mode,type:entry.type,sha:entry.sha};
}
function sameTuple(a,b) {
 return !!a && !!b && a.mode===b.mode && a.type===b.type && a.sha===b.sha;
}
function exactStringSet(a,b,label) {
 const sa=[...a].sort(),sb=[...b].sort();
 if(sa.length!==sb.length || new Set(a).size!==a.length ||
    sa.some((v,i)=>v!==sb[i]))
  throw Error(label+" is not the exact accepted path set");
}
async function review579Overlay(spec, getTree, treeHash) {
 // The caller must first verify the independent current output acceptance and
 // every explicit evidence binding. This function checks tree integration only.
 if(spec.freshMainCommit!==CURRENT_BASE_COMMIT ||
    spec.baseTree!==CURRENT_BASE_TREE ||
    spec.acceptedOutputBaseCommit!==ACCEPTED_OUTPUT_BASE_COMMIT ||
    spec.compatibilityReviewSha256!==COMPATIBILITY_REVIEW_SHA256 ||
    !/^[0-9a-f]{40}$/.test(spec.finalTree))
  throw Error("Current immutable base mismatch; obtain fresh compatibility review");
 if(!Array.isArray(spec.acceptedOutputFiles) ||
    !Array.isArray(spec.allowedEvidenceEntries) || !Array.isArray(spec.entries))
  throw Error("Missing independent acceptance or explicit overlay list");
 const outputEntries=spec.acceptedOutputFiles.map(f=>{
  if(!Number.isSafeInteger(f.bytes)||f.bytes<0||
     !/^[0-9a-f]{64}$/.test(f.sha256)||
     !/^[0-9a-f]{40}$/.test(f.gitBlobSha1))
   throw Error("Incomplete accepted output identity");
  return checkedTuple({path:f.path,mode:"100644",type:"blob",sha:f.gitBlobSha1});
 });
 exactStringSet(outputEntries.map(e=>e.path),
  [...EXISTING_METADATA_PATHS,HISTORY_PATH],"Accepted output manifest");
 const evidenceEntries=spec.allowedEvidenceEntries.map(checkedTuple);
 for(const e of evidenceEntries)
  if(!e.path.startsWith(OWNED_VALIDATION_PREFIX))
   throw Error("Evidence outside the owned validation directory: "+e.path);
 const approved=[...outputEntries,...evidenceEntries],expected=new Map();
 for(const e of approved) {
  if(expected.has(e.path))throw Error("Duplicate independently allowed path");
  expected.set(e.path,e);
 }
 const supplied=spec.entries.map(checkedTuple);
 exactStringSet(supplied.map(e=>e.path),approved.map(e=>e.path),"Final overlay");
 for(const e of supplied)
  if(!sameTuple(e,expected.get(e.path)))
   throw Error("Final overlay identity differs from accepted identity: "+e.path);
 if(spec.finalReviewPath && expected.has(spec.finalReviewPath))
  throw Error("Final-tree review must not be self-referential");
 const verifiedTrees=new Map();
 async function checkedTree(sha) {
  if(verifiedTrees.has(sha))return verifiedTrees.get(sha);
  const tree=await getTree(sha);
  if(!tree||tree.sha!==sha||tree.truncated||!Array.isArray(tree.tree)||
     treeHash(tree.tree)!==sha)
   throw Error("Unverified Git tree "+sha);
  verifiedTrees.set(sha,tree);
  return tree;
 }
 async function lookup(treeId,path) {
  const parts=path.split("/");
  for(let i=0;i<parts.length;i++) {
   const tree=await checkedTree(treeId);
   const entry=tree.tree.find(e=>e.path===parts[i]);
   if(!entry)return null;
   if(i===parts.length-1)return entry;
   if(entry.type!=="tree"||entry.mode!=="040000")
    throw Error("Non-directory in protected path: "+path);
   treeId=entry.sha;
  }
  throw Error("Empty lookup path");
 }
 for(const e of outputEntries) {
  const old=await lookup(spec.baseTree,e.path);
  if(e.path===HISTORY_PATH) {
   if(old)throw Error("Target history is already present; review current state");
  } else if(!old||old.type!=="blob"||old.mode!=="100644"||sameTuple(old,e)) {
   throw Error("Expected one of seven existing metadata replacements: "+e.path);
  }
 }
 for(const e of evidenceEntries) {
  const old=await lookup(spec.baseTree,e.path);
  if(old&&!sameTuple(old,e))
   throw Error("Would overwrite an existing evidence path: "+e.path);
 }
 for(const p of TEMPORARY_CONTROLLER_PATHS) {
  if(await lookup(spec.baseTree,p))throw Error("Temporary controller path exists on base: "+p);
  if(await lookup(spec.finalTree,p))throw Error("Temporary controller path exists in final tree: "+p);
 }
 const result=await compareOverlayTrees(spec.baseTree,spec.finalTree,
  supplied,checkedTree,treeHash);
 exactStringSet(result.modified,EXISTING_METADATA_PATHS,"Modified paths");
 if(!result.added.includes(HISTORY_PATH))
  throw Error("Missing new target history");
 for(const p of result.added)
  if(p!==HISTORY_PATH&&!p.startsWith(OWNED_VALIDATION_PREFIX))
   throw Error("Unexpected addition "+p);
 for(const p of result.reused)
  if(!p.startsWith(OWNED_VALIDATION_PREFIX))
   throw Error("Unexpected reused metadata path "+p);
 return {
  schema:"continuation-local-fullness-exact-tree-comparison/v1",
  result:"accepted",
  scope:"Tree identity and explicit overlay only; independent output, source and execution acceptance are separate prerequisites.",
  baseCommit:CURRENT_BASE_COMMIT,
  acceptedOutputBaseCommit:ACCEPTED_OUTPUT_BASE_COMMIT,
  compatibilityReviewSha256:COMPATIBILITY_REVIEW_SHA256,
  baseTree:spec.baseTree,
  finalTree:spec.finalTree,
  acceptedOutputFiles:spec.acceptedOutputFiles,
  allowedEvidenceEntries:evidenceEntries,
  temporaryControllerPathsAbsent:TEMPORARY_CONTROLLER_PATHS,
  everyOtherMainTuplePreserved:true,
  ...result
 };
}
return {compareOverlayTrees,review579Overlay,CURRENT_BASE_COMMIT,CURRENT_BASE_TREE};

