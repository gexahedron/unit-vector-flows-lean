/*
 * Pure preparation of the already reviewed render receiver.
 * No network, filesystem, execution, Git mutation, or receiver launch.
 *
 * repinRenderReceiver577a({
 *   receiverText, workflowText,                 // exact original reviewed baselines
 *   sourceCommit, runId, attempt,
 *   artifact: {id, name, size_in_bytes, sha256}, // actual successful-render identity
 *   sourceCommitMetadata,                     // official /git/commits/<sourceCommit>
 *   officialRun, officialArtifact,            // exact official run attempt / artifact
 *   recursiveGitTree,                         // complete recursive API inventory
 *   sourcePins: {
 *     "blueprint/evidence/continuation-class-constancy-577a/render_blueprint.py":
 *       {git_blob_sha1, sha256},
 *     ".github/workflows/continuation-class-blueprint-577a.yml":
 *       {git_blob_sha1, sha256},
 *     "blueprint/build.py": {git_blob_sha1, sha256}
 *   }
 * })
 *
 * The complete tree is rebuilt as Git tree objects and checked against the
 * actual root tree from sourceCommitMetadata. API responses queried by the
 * commit SHA or by that root-tree SHA are both supported. No missing subtree
 * can be accepted solely on a supplied truncated:false flag.
 *
 * Only the receiver's SOURCE...TREE_SHA256 constant block and the workflow's
 * single frozen-checkout ref can change. Baseline Git and SHA-256 hashes are
 * required first. The legacy reviewed renderer pins are retained only to
 * permit exact historical roundtrip verification; the current optimized
 * renderer helper is 67b20f118b4a5f1e9820eea4e552a3a4831aee16.
 *
 * Return {files, diagnostics}. Actual publication and execution belong to the
 * integrator after reviewing these returned bytes and real provider identities.
 */

function utf8Bytes(s) {
  const out = [];
  for (const ch of s) {
    let c = ch.codePointAt(0);
    if (c >= 0xD800 && c <= 0xDFFF) c = 0xFFFD;
    if (c < 128) out.push(c);
    else if (c < 2048) out.push(192 | (c >>> 6), 128 | (c & 63));
    else if (c < 65536) out.push(224 | (c >>> 12), 128 | ((c >>> 6) & 63), 128 | (c & 63));
    else out.push(240 | (c >>> 18), 128 | ((c >>> 12) & 63), 128 | ((c >>> 6) & 63), 128 | (c & 63));
  }
  return out;
}
function shaPadding(bytes) {
  const padded = new Uint8Array(Math.ceil((bytes.length + 9) / 64) * 64);
  padded.set(bytes); padded[bytes.length] = 128;
  const bits = BigInt(bytes.length) * 8n;
  for (let i = 0; i < 8; i++) padded[padded.length - 1 - i] = Number((bits >> BigInt(8*i)) & 255n);
  return padded;
}
function sha256Bytes(bytes) {
  const K = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const p = shaPadding(bytes), view = new DataView(p.buffer), w = new Uint32Array(64);
  const r = (x,n) => (x >>> n) | (x << (32-n));
  for (let offset=0; offset<p.length; offset+=64) {
    for(let i=0;i<16;i++) w[i]=view.getUint32(offset+i*4,false);
    for(let i=16;i<64;i++) {
      const x=w[i-15], y=w[i-2];
      w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;
    }
    let [a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++) {
      const t1=(h+(r(e,6)^r(e,11)^r(e,25))+((e&f)^((~e)&g))+K[i]+w[i])>>>0;
      const t2=((r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    const V=[a,b,c,d,e,f,g,h];
    for(let i=0;i<8;i++) H[i]=(H[i]+V[i])>>>0;
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function sha256Utf8(s) { return sha256Bytes(utf8Bytes(s)); }
function sha1Bytes(bytes) {
  const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];
  const p=shaPadding(bytes), view=new DataView(p.buffer), w=new Uint32Array(80);
  const l=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let o=0;o<p.length;o+=64) {
    for(let i=0;i<16;i++) w[i]=view.getUint32(o+4*i,false);
    for(let i=16;i<80;i++) w[i]=l(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let [a,b,c,d,e]=H;
    for(let i=0;i<80;i++) {
      let f,k;
      if(i<20){f=(b&c)|((~b)&d);k=0x5a827999;}
      else if(i<40){f=b^c^d;k=0x6ed9eba1;}
      else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}
      else {f=b^c^d;k=0xca62c1d6;}
      const t=(l(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=l(b,30)>>>0;b=a;a=t;
    }
    const V=[a,b,c,d,e];for(let i=0;i<5;i++)H[i]=(H[i]+V[i])>>>0;
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlobUtf8(s) {
  const bytes=utf8Bytes(s);
  return sha1Bytes(utf8Bytes("blob "+bytes.length+"\0").concat(bytes));
}

function verifyCompleteRenderTree577a(response, sourceCommit, sourceTreeSha) {
  const require = (x,m) => { if (!x) throw Error(m); };
  const hex40 = x => typeof x === "string" && /^[a-f0-9]{40}$/.test(x);
  require(response && response.truncated === false && Array.isArray(response.tree),
    "A complete, nontruncated recursive Git tree is required");
  require(hex40(sourceCommit) && hex40(sourceTreeSha) &&
    (response.sha === sourceCommit || response.sha === sourceTreeSha),
    "Tree response is not bound to the exact source commit/root tree");
  const entries = new Map(), children = new Map([["", []]]), blobSizes = new Map();
  for (const item of response.tree) {
    const path = item.path;
    require(typeof path === "string" && /^[ -~]+$/.test(path) &&
      path.split("/").every(p => p !== "" && p !== "." && p !== "..") &&
      !entries.has(path) && hex40(item.sha), "Invalid or duplicate Git tree path/object");
    if (item.type === "tree") {
      require(item.mode === "040000", "Unexpected directory mode");
      children.set(path, []);
    } else {
      require(item.type === "blob" && ["100644","100755"].includes(item.mode) &&
        Number.isSafeInteger(item.size) && item.size >= 0,
        "Receiver permits only regular frozen source blobs with exact integer sizes");
      require(!blobSizes.has(item.sha) || blobSizes.get(item.sha) === item.size,
        "Inconsistent byte size for one shared blob");
      blobSizes.set(item.sha, item.size);
    }
    entries.set(path, item);
  }
  for (const [path,item] of entries) {
    const cut = path.lastIndexOf("/"), parent = cut < 0 ? "" : path.slice(0,cut);
    require(children.has(parent), "Incomplete recursive tree: missing parent " + parent);
    children.get(parent).push({name:path.slice(cut+1), item});
  }
  const dirs = [...children.keys()];
  // The root has depth zero; a top-level directory has depth one.
  dirs.sort((a,b) => (b === "" ? 0 : b.split("/").length) -
    (a === "" ? 0 : a.split("/").length) || (a < b ? -1 : a > b ? 1 : 0));
  let computedRoot;
  for (const dir of dirs) {
    const list = children.get(dir).slice().sort((a,b) => {
      const x=a.name+(a.item.type==="tree"?"/":"\0"),
        y=b.name+(b.item.type==="tree"?"/":"\0");
      return x<y?-1:x>y?1:0;
    });
    const body=[];
    for (const {name,item} of list) {
      const mode=item.type==="tree"?"40000":item.mode;
      body.push(...utf8Bytes(mode+" "+name+"\0"));
      for(let i=0;i<40;i+=2)body.push(parseInt(item.sha.slice(i,i+2),16));
    }
    const oid=sha1Bytes(utf8Bytes("tree "+body.length+"\0").concat(body));
    if(dir==="")computedRoot=oid;
    else require(oid===entries.get(dir).sha,"Incomplete/corrupt subtree inventory: "+dir);
  }
  require(computedRoot===sourceTreeSha,"Full recursive inventory does not reconstruct the source root tree");
  const blobs=[...entries.values()].filter(x=>x.type==="blob").sort((a,b)=>
    a.path<b.path?-1:a.path>b.path?1:0);
  const descriptor=blobs.map(x=>x.path+"\0"+x.mode+"\0"+x.sha+"\0"+String(x.size)+"\n").join("");
  return {entries, fileCount:blobs.length, descriptorSha256:sha256Utf8(descriptor),
    descriptorBytes:utf8Bytes(descriptor).length, rootTreeSha1:computedRoot,
    completeTreeEntries:entries.size};
}

function repinRenderReceiver577a(input) {
  const require=(x,m)=>{if(!x)throw Error(m);};
  const REPOSITORY="gexahedron/unit-vector-flows-lean";
  const BRANCH="codex/continuation-class-local-constancy-20261209-577a";
  const RECEIVER="blueprint/evidence/continuation-class-constancy-577a/receive_render.py";
  const RECEIVER_WORKFLOW=".github/workflows/continuation-class-render-receive-577a.yml";
  const RENDERER="blueprint/evidence/continuation-class-constancy-577a/render_blueprint.py";
  const RENDER_WORKFLOW=".github/workflows/continuation-class-blueprint-577a.yml";
  const BUILDER="blueprint/build.py";
  const BASE_SOURCE="ae1f60896f63e47f1d9682472e7510ece6c2723b";
  const BASE_RECEIVER_BLOB="126d8740270df1de5c0cde45c8052c380983a816";
  const BASE_RECEIVER_SHA="8e8e4f55bcffe45ab46a8123af4dce2fbbba1fe0407a44479cd2eeb77733e44f";
  const BASE_WORKFLOW_BLOB="4b7b641e77bf2ab5231388c49aa5fed5f8c8a649";
  const BASE_WORKFLOW_SHA="220dabb30de3c0b84f3ef5a63cb2fb1082f89fdea8d9cb24516ccf7a0bbe31ee";
  const REVIEWED_PINS={
    [RENDERER]:[
      ["67b20f118b4a5f1e9820eea4e552a3a4831aee16","0350dce18969fc8fa13af3ec9a29ab2b99daddf97bb794212245ebd2d57a5f5b"],
      ["97bbb04fa6e54d4a794e89c4434e207ab2c13e07","709146a92f80824f2621ccabe7f6f85a1c088cbd9b7f91c940a0b41f9454e2bd"]
    ],
    [RENDER_WORKFLOW]:[
      ["3b1e95f7ce32d756b46445204bfa7b5fe284680d","c918eb8aad0135e4cddea0290941641f4a5a94962ecc30861c3171904ad9c136"],
      ["88375ac27b1ca84889c66ada77b80c36a9238ddd","8bff0d2dc28da58dbb41314a552a0bcac0db946e6afe5683350e2745b008066b"]
    ],
    [BUILDER]:[
      ["ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7","fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"]
    ]
  };
  const hex40=x=>typeof x==="string"&&/^[a-f0-9]{40}$/.test(x);
  const hex64=x=>typeof x==="string"&&/^[a-f0-9]{64}$/.test(x);
  const positive=x=>Number.isSafeInteger(x)&&x>0;
  const equalKeys=(o,keys)=>o && JSON.stringify(Object.keys(o).sort())===JSON.stringify([...keys].sort());
  require(typeof input.receiverText==="string" &&
    sha256Utf8(input.receiverText)===BASE_RECEIVER_SHA &&
    gitBlobUtf8(input.receiverText)===BASE_RECEIVER_BLOB, "Original reviewed receiver bytes differ");
  require(typeof input.workflowText==="string" &&
    sha256Utf8(input.workflowText)===BASE_WORKFLOW_SHA &&
    gitBlobUtf8(input.workflowText)===BASE_WORKFLOW_BLOB, "Original reviewed receiver workflow bytes differ");
  require(hex40(input.sourceCommit)&&positive(input.runId)&&positive(input.attempt),
    "Supply the actual source commit and positive integer run/attempt");
  const artifact=input.artifact, run=input.officialRun, official=input.officialArtifact;
  require(artifact && positive(artifact.id)&&positive(artifact.size_in_bytes)&&hex64(artifact.sha256) &&
    artifact.name==="continuation-blueprint-577a-"+input.runId+"-"+input.attempt,
    "Supply the exact artifact id/name/bytes/SHA-256");
  const expectedRun={id:input.runId,run_attempt:input.attempt,head_sha:input.sourceCommit,
    head_branch:BRANCH,event:"push",path:RENDER_WORKFLOW,status:"completed",conclusion:"success"};
  require(run && Object.entries(expectedRun).every(([k,v])=>run[k]===v) &&
    run.repository?.full_name===REPOSITORY && run.head_repository?.full_name===REPOSITORY,
    "Official successful render run does not match all pinned identities");
  const artifactRun={id:input.runId,repository_id:1477884363,head_repository_id:1477884363,
    head_branch:BRANCH,head_sha:input.sourceCommit};
  require(official && official.id===artifact.id && official.name===artifact.name &&
    official.expired===false && official.size_in_bytes===artifact.size_in_bytes &&
    official.digest==="sha256:"+artifact.sha256 &&
    equalKeys(official.workflow_run,Object.keys(artifactRun)) &&
    Object.entries(artifactRun).every(([k,v])=>official.workflow_run[k]===v),
    "Official artifact does not match the exact successful source/run/provider bytes");
  const commit=input.sourceCommitMetadata;
  require(commit && commit.sha===input.sourceCommit && hex40(commit.tree?.sha) &&
    commit.url==="https://api.github.com/repos/"+REPOSITORY+"/git/commits/"+input.sourceCommit,
    "Source commit metadata must bind the actual root Git tree");
  const tree=verifyCompleteRenderTree577a(input.recursiveGitTree,input.sourceCommit,commit.tree.sha);
  require(equalKeys(input.sourcePins,[RENDERER,RENDER_WORKFLOW,BUILDER]),"Supply exactly the three source pins");
  for(const path of [RENDERER,RENDER_WORKFLOW,BUILDER]){
    const p=input.sourcePins[path],entry=tree.entries.get(path);
    require(p&&hex40(p.git_blob_sha1)&&hex64(p.sha256)&&entry?.type==="blob"&&entry.sha===p.git_blob_sha1,
      "Source pin differs from exact frozen Git tree: "+path);
    require(REVIEWED_PINS[path].some(([g,s])=>g===p.git_blob_sha1&&s===p.sha256),
      "Unreviewed renderer/workflow/builder pin: "+path);
  }
  const outputs=["blueprint/index.html","blueprint/dependency_graph.svg",
    "blueprint/archived.html","blueprint/bundled.html"];
  require(outputs.every(p=>tree.entries.get(p)?.type==="blob"),"Missing original generated output in frozen source");
  const helperPin=input.sourcePins[RENDERER], workflowPin=input.sourcePins[RENDER_WORKFLOW],
    builderPin=input.sourcePins[BUILDER];
  const block=[
    'SOURCE = "'+input.sourceCommit+'"',
    "RUN_ID, ATTEMPT = "+input.runId+", "+input.attempt,
    "ARTIFACT_ID = "+artifact.id,
    'ARTIFACT_NAME = "'+artifact.name+'"',
    "ZIP_BYTES = "+artifact.size_in_bytes,
    'ZIP_SHA256 = "'+artifact.sha256+'"',
    'SOURCE_WORKFLOW = "'+RENDER_WORKFLOW+'"',
    'SOURCE_HELPER = "'+RENDERER+'"',
    "SOURCE_PINS = {",
    '    SOURCE_HELPER: ("'+helperPin.git_blob_sha1+'",',
    '                    "'+helperPin.sha256+'"),',
    '    SOURCE_WORKFLOW: ("'+workflowPin.git_blob_sha1+'",',
    '                      "'+workflowPin.sha256+'"),',
    '    "blueprint/build.py": ("'+builderPin.git_blob_sha1+'",',
    '                          "'+builderPin.sha256+'"),',
    "}",
    "TREE_FILES = "+tree.fileCount,
    'TREE_SHA256 = "'+tree.descriptorSha256+'"'
  ].join("\n");
  const begin='SOURCE = "'+BASE_SOURCE+'"\n', end='\nOUTPUTS = (';
  const a=input.receiverText.indexOf(begin),b=input.receiverText.indexOf(end,a);
  require(a>=0&&b>a&&input.receiverText.indexOf(begin,a+1)<0&&input.receiverText.indexOf(end,b+1)<0,
    "Original receiver constant-block boundaries are not unique");
  const prefix=input.receiverText.slice(0,a),suffix=input.receiverText.slice(b);
  const receiverText=prefix+block+suffix;
  require(receiverText.slice(0,a)===prefix&&receiverText.slice(a+block.length)===suffix,
    "Receiver code outside the original pin block changed");
  const oldCheckout="          ref: "+BASE_SOURCE+"\n          path: .render-frozen-577a";
  const newCheckout="          ref: "+input.sourceCommit+"\n          path: .render-frozen-577a";
  require(input.workflowText.split(oldCheckout).length===2,
    "Original frozen checkout ref is not unique");
  const workflowText=input.workflowText.replace(oldCheckout,newCheckout);
  require(workflowText.replace(newCheckout,oldCheckout)===input.workflowText,
    "Receiver workflow changed outside the frozen checkout ref");
  const files={[RECEIVER]:receiverText,[RECEIVER_WORKFLOW]:workflowText};
  return {files,diagnostics:{
    sourceCommit:input.sourceCommit,sourceTreeSha1:tree.rootTreeSha1,
    runId:input.runId,attempt:input.attempt,artifactId:artifact.id,artifactName:artifact.name,
    artifactBytes:artifact.size_in_bytes,artifactSha256:artifact.sha256,
    sourceTreeEntries:tree.completeTreeEntries,sourceTreeFiles:tree.fileCount,
    sourceTreeDescriptorBytes:tree.descriptorBytes,sourceTreeDescriptorSha256:tree.descriptorSha256,
    sourceInputFiles:tree.fileCount-4,sourcePins:input.sourcePins,
    receiverPrefixAndSuffixUnchanged:true,workflowOnlyFrozenCheckoutRefChanged:true,
    candidateFiles:Object.fromEntries(Object.entries(files).map(([path,text])=>[path,
      {bytes:utf8Bytes(text).length,sha256:sha256Utf8(text),git_blob_sha1:gitBlobUtf8(text)}])),
    noRemoteMutations:true,noReceiverExecution:true,
    mathematicalAcceptanceClaimed:false
  }};
}
