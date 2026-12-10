function checkActualExecution12c(input,H,helperSha) {
  const fail=(ok,message)=>{if(!ok)throw Error(message)};
  const scalar=s=>{for(let i=0;i<s.length;i++){const c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){fail(i+1<s.length&&s.charCodeAt(i+1)>=0xdc00&&s.charCodeAt(i+1)<=0xdfff,"Unpaired UTF-16 high surrogate");i++}else fail(c<0xdc00||c>0xdfff,"Unpaired UTF-16 low surrogate")}return s};
  const identity=s=>{scalar(s);const x=H.identity("",s);return {bytes:x.bytes,sha256:x.sha256,gitBlobSha1:x.gitBlobSha1}};
  const ordered=v=>Array.isArray(v)?v.map(ordered):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,ordered(v[k])])):v);
  const same=(a,b)=>JSON.stringify(ordered(a))===JSON.stringify(ordered(b));
  const encoded=(v,sort=false)=>JSON.stringify(sort?ordered(v):v,null,2)+"\n";
  const loads=raw=>{
    const result=JSON.parse(raw), stack=[];
    for(let i=0;i<raw.length;i++){
      const ch=raw[i];
      if(ch==='"'){
        const start=i++;
        while(i<raw.length){if(raw[i]==="\\"){i+=2;continue}if(raw[i]==='"')break;i++}
        fail(i<raw.length,"Unterminated JSON string");
        const top=stack[stack.length-1];
        if(top&&top.object&&top.key){const key=JSON.parse(raw.slice(start,i+1));fail(!top.keys.has(key),"Duplicate JSON key: "+key);top.keys.add(key);top.key=false}
      }else if(ch==="{")stack.push({object:true,key:true,keys:new Set()});
      else if(ch==="[")stack.push({object:false});
      else if(ch==="}"||ch==="]")stack.pop();
      else if(ch===","){const top=stack[stack.length-1];if(top&&top.object)top.key=true}
    }
    return result;
  };
  const fields=(v,expected,context)=>{for(const [k,x]of Object.entries(expected))fail(same(v[k],x),context+": "+k)};
  const manifest=loads(input.manifestRaw), review=loads(input.reviewRaw), bindings=loads(input.bindingsRaw);
  const run=loads(input.runRaw), jobs=loads(input.jobsRaw), log=scalar(input.logRaw);
  const MANIFEST_SHA="da2325c383a44a3a09cacf4956f7edf3382a0d5dda46a2f44775de58d08aaa2f";
  const BASE="12c328d9fde7d002071c04dbacc8672493899ad8", EVIDENCE="37b6f1dc37b45c40869763fcede233fb9658f439", PROOF="8aae6fe5829cafb925b5882268572ce5dbfa2054";
  const MANIFEST_PATH="docs/validation/continuation-local-fullness-4f58/metadata-publication-manifest-12c.json";
  const REPOSITORY="gexahedron/unit-vector-flows-lean", BRANCH="work/continuation-local-fullness-reconstruction-4f58";
  const WORKFLOW=".github/workflows/continuation-local-fullness-reconstruction-4f58.yml", JOB="reconstruct-and-publish-reviewed-text";
  const STEPS=["Set up job","Load and verify the two exact reviewed public sources","Reconstruct the exact eight reviewed output byte strings","Independently verify all eight files then create only their text blobs","Complete job"];
  const WRITE_SCOPE="Only POST /repos/gexahedron/unit-vector-flows-lean/git/blobs with encoding=utf-8";
  const COUNTS=[0,1,2,3,4,5,6,7,8,8];
  fail(identity(input.manifestRaw).sha256===MANIFEST_SHA,"Accepted manifest changed");
  fail(identity(input.reviewRaw).sha256===manifest.generatedDiffReviewSha256&&review.result==="accepted","Independent output acceptance changed");
  fail(same(manifest.files,review.reviewedFiles),"Accepted output identities disagree");
  const files=manifest.files;
  fail(files.length===8&&manifest.fileCount===8,"Expected eight accepted files");
  fail(files.reduce((s,x)=>s+x.bytes,0)===16084872&&manifest.totalBytes===16084872,"Expected exact accepted byte total");
  fail(files.every(x=>same(Object.keys(x).sort(),["bytes","gitBlobSha1","path","sha256"])),"Unexpected accepted identity fields");
  const controller=bindings.controllerCommit, control=bindings.publicControlCommit;
  for(const v of [controller,control,bindings.controllerTree])fail(/^[0-9a-f]{40}$/.test(v),"Unfilled commit pin");
  for(const v of [bindings.reconstructionSha256,bindings.publisherSha256,bindings.workflowSha256,bindings.independentSourceReviewSha256])fail(/^[0-9a-f]{64}$/.test(v),"Unfilled source pin");
  fields(run,{id:bindings.runId,run_attempt:1,event:"push",head_sha:controller,head_branch:BRANCH,path:WORKFLOW,workflow_id:bindings.workflowId,status:"completed",conclusion:"success"},"Provider run identity");
  fail(run.repository.full_name===REPOSITORY,"Wrong provider repository");
  fail(run.html_url==="https://github.com/"+REPOSITORY+"/actions/runs/"+bindings.runId,"Wrong provider run URL");
  fail(jobs.total_count===1&&jobs.jobs.length===1,"Expected one job");
  const job=jobs.jobs[0];
  fields(job,{id:bindings.jobId,run_id:bindings.runId,head_sha:controller,name:JOB,status:"completed",conclusion:"success"},"Provider job identity");
  if("run_attempt" in job)fail(job.run_attempt===1,"Unexpected job attempt");
  fail(same(job.steps.map(x=>x.name),STEPS),"Unexpected job steps");
  fail(job.steps.every(x=>x.status==="completed"&&x.conclusion==="success"),"Unsuccessful job step");
  const lines=log.split(/\r\n|\n|\r/).map(x=>x.replace(/^\d{4}-\d{2}-\d{2}T[0-9:.]+Z /,""));
  const verified=lines.filter(x=>x.startsWith("VERIFIED_PUBLIC_SOURCE "));
  fail(same(verified,["VERIFIED_PUBLIC_SOURCE reconstruct_reviewed_metadata_4f58.py "+bindings.reconstructionSha256,"VERIFIED_PUBLIC_SOURCE publish_reconstructed_metadata_4f58.py "+bindings.publisherSha256]),"Logged bootstrap hashes differ from reviewed source");
  const sourceMarker="CONTINUATION_RECONSTRUCTION_SOURCE_RECEIPT_V1 ", publisherMarker="CONTINUATION_RECONSTRUCTION_RECEIPT_V1 ";
  const reconstructions=lines.filter(x=>x.startsWith(sourceMarker)).map(x=>loads(x.slice(sourceMarker.length)));
  const checkpoints=lines.filter(x=>x.startsWith(publisherMarker)).map(x=>loads(x.slice(publisherMarker.length)));
  fail(reconstructions.length===1&&checkpoints.length===10,"Unexpected receipt count");
  fail(!lines.some(x=>x.startsWith("CONTINUATION_RECONSTRUCTION_RECEIPT_FILE_UNAVAILABLE")),"Publication receipt file unavailable");
  const reconstruction=reconstructions[0], reconstructionRaw=encoded(reconstruction,true);
  const common={publicationBaseCommit:BASE,acceptedEvidenceCommit:EVIDENCE,proofSourceCommit:PROOF,acceptedBindingsSha256:manifest.acceptedBindingsSha256,generatedDiffReviewSha256:manifest.generatedDiffReviewSha256,originalManifestCommit:control,originalManifestPath:MANIFEST_PATH,originalManifestSha256:MANIFEST_SHA,acceptedGeneratedTimestamp:manifest.generatedTimestamp,noLeanRun:true};
  fields(reconstruction,{...common,schema:"continuation-local-fullness-exact-metadata-reconstruction/v1",result:"exact-reviewed-bytes-reconstructed",publicationBaseTree:manifest.publicationBaseTree,publicControlCommit:control,generatedComparisonSha256:manifest.generatedComparisonSha256,candidateSha256:manifest.candidateSha256,updaterSha256:manifest.updaterSha256,controllerSha256:bindings.reconstructionSha256,baselineBuilderInputs:5368,ownedSourceFiles:8,protectedInputCount:5375,builderExitCode:0,builderAndUpdaterUnchanged:true,byteReconstructionOnly:true,remoteMutationPerformed:false,outputs:files},"Reconstruction receipt");
  const time=reconstruction.actualTimestampBeforeReplacement;
  fail(typeof time==="string"&&/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|[+-]\d{2}:\d{2})$/.test(time)&&Number.isFinite(Date.parse(time)),"Runtime timestamp lacks valid timezone/date");
  const provenance=reconstruction.timestampProvenance,html=files.find(x=>x.path==="blueprint/index.html");
  fields(provenance,{confirmedPublicManifestCommit:control,manifestPath:MANIFEST_PATH,manifestSha256:MANIFEST_SHA,jsonPointer:"/generatedTimestamp",occurrencesReplaced:1,htmlSha256AfterReplacement:html.sha256},"Timestamp provenance");
  fail(/^[0-9a-f]{64}$/.test(provenance.htmlSha256BeforeReplacement),"Invalid pre-restoration HTML identity");
  const summaries=[];
  for(const line of lines)if(line.startsWith("{")){let value;try{value=loads(line)}catch{continue}if(value&&typeof value==="object"&&!Array.isArray(value)&&value.result==="exact-reviewed-bytes-reconstructed")summaries.push(value)}
  fail(same(summaries,[{result:"exact-reviewed-bytes-reconstructed",outputs:8,bytes:manifest.totalBytes,receiptSha256:identity(reconstructionRaw).sha256}]),"Actual reconstruction summary is unbound");
  fail(same(checkpoints.map(x=>x.uploaded.length),COUNTS),"Unexpected publication progress sequence");
  checkpoints.forEach((checkpoint,index)=>{
    fail(!["error","errorType","stoppedPhase"].some(k=>Object.hasOwn(checkpoint,k)),"Publication error");
    const count=COUNTS[index],uploads=files.slice(0,count).map(spec=>({...spec,returnedGitBlobSha1:spec.gitBlobSha1,encoding:"utf-8"}));
    const status=index===0?"eight-original-reviewed-text-outputs-verified":index===9?"eight-original-reviewed-text-blobs-verified":"confirmed-"+count+"-of-eight-text-blobs";
    fields(checkpoint,{...common,schema:"continuation-local-fullness-reconstructed-eight-text-publication/v1",mode:"publish",proofRunId:48451753075,publisherSourceSha256:bindings.publisherSha256,reconstructionSourceSha256:bindings.reconstructionSha256,controllerCommit:controller,reconstructionReceiptSha256:identity(reconstructionRaw).sha256,allEightOriginalByteIdentitiesVerifiedBeforeAnyPost:true,permittedWrite:WRITE_SCOPE,selected:files,uploaded:uploads,status},"Publication checkpoint "+index);
  });
  const publication=checkpoints[checkpoints.length-1],publicationRaw=encoded(publication);
  const comparison={schema:"continuation-local-fullness-actual-execution-comparison/v1",result:"ready-for-independent-execution-review",publicationBaseCommit:BASE,acceptedEvidenceCommit:EVIDENCE,publicControlCommit:control,controllerCommit:controller,runId:bindings.runId,jobId:bindings.jobId,inputBindings:identity(input.bindingsRaw),providerRun:identity(input.runRaw),providerJobs:identity(input.jobsRaw),completeJobLog:identity(input.logRaw),sourceReconstructionReceipt:identity(reconstructionRaw),finalPublicationReceipt:identity(publicationRaw),publicationCheckpointUploadedCounts:COUNTS,confirmedOutputs:files,confirmedOutputCount:8,confirmedTotalBytes:manifest.totalBytes,baselineBuilderInputs:5368,ownedSourceFiles:8,protectedInputCount:5375,reviewerBuilderOrLeanRuns:0,reviewerRemoteMutations:0,comparisonHelperSha256:helperSha,originalPythonHelperSha256:"67bbcd21def58fd0acfb2b85cc82ea3ea1df090aba37544ba2e79df80fee3933",hashHelper:{bytes:3020,sha256:"af51588e53d12d5bde938d7f023cd99aa743f21f9a8b31935132482ae3a0a659",gitBlobSha1:"5829b329137a0d888a3b3ee9c38400e0b95ef6ba"},executionMode:"Read-only JavaScript port of the prepared Python comparison while the workspace was offline; all provider, JSON, hash, source, census, timestamp and ordered publication checks retained."};
  return {comparison,comparisonRaw:encoded(comparison),reconstruction,reconstructionRaw,publication,publicationRaw,checkpoints,run,jobs,bindings};
}
