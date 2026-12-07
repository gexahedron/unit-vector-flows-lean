function buildAcceptedMetadata(input, edits, sha256) {
  const fail = message => { throw new Error(message); };
  const clone = value => JSON.parse(JSON.stringify(value));
  const json = value => JSON.stringify(value, null, 2) + "\n";
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const groups = [...new Set(input.groups ?? [])];
  if (!groups.length || groups.some(g => !["face", "ordinary"].includes(g)))
    fail("Select only the independently accepted face and/or ordinary groups.");
  if (!/^[a-f0-9]{40}$/.test(input.target_commit ?? ""))
    fail("An immutable current metadata target is required.");
  const selectedIds = new Set(groups.flatMap(g => edits.independent_groups[g].actions));
  const patches = edits.patches.filter(p => selectedIds.has(p.id));
  const read = path => typeof input.files?.[path] === "string"
    ? input.files[path] : fail("Missing current file: " + path);
  if (!/^\d{4}-\d{2}-\d{2}$/.test(input.review_date ?? ""))
    fail("A concrete review date is required.");
  const accepted = {};
  for (const group of groups) {
    const gate = input.gates?.[group], expected = edits.independent_groups[group];
    if (!gate || gate.enabled !== true || gate.independent_artifact_acceptance !== true ||
        gate.full_contract_review !== true)
      fail("Acceptance gate remains closed for " + group);
    if (!Number.isSafeInteger(gate.run_id) || gate.run_id <= 0)
      fail("An actual accepted run identifier is required for " + group);
    if (gate.proof_source_commit !== expected.source_commit ||
        gate.fresh_roots !== expected.expected_root_count ||
        gate.implementation_origins !== expected.expected_origin_count ||
        gate.required_public_heads !== expected.expected_public_heads)
      fail("Accepted source/scope mismatch for " + group);
    if (gate.compatibility_reviewed_target !== input.target_commit)
      fail("Current-target compatibility review is missing for " + group);
    if (!/^blueprint\/evidence\/[A-Za-z0-9_./-]+\.json$/.test(gate.report_path ?? "") ||
        gate.report_path.includes("..") || !/^[a-f0-9]{64}$/.test(gate.report_sha256 ?? ""))
      fail("A concrete accepted evidence path and SHA-256 are required for " + group);
    if (sha256(read(gate.report_path)) !== gate.report_sha256)
      fail("Accepted evidence bytes changed for " + group);
    accepted[group] = clone(gate);
  }
  if (groups.includes("face")) {
    const generic = edits.generic_acceptance;
    if (sha256(read(generic.path)) !== generic.sha256 ||
        JSON.parse(read(generic.path)).proof_source_commit !== generic.proof_source_commit)
      fail("The accepted generic construction evidence changed.");
  }
  const selectedHashes = Object.fromEntries(Object.entries(edits.source_hashes).filter(([p]) =>
    p.startsWith("JainFirst/Pairwise/") ? groups.includes("ordinary") : groups.includes("face")));
  for (const [path, digest] of Object.entries(selectedHashes))
    if (sha256(read(path)) !== digest) fail("Merged exact source missing or changed: " + path);

  const paths = {
    milestones:"blueprint/milestones.json", catalogue:"blueprint/atomic/catalogue.json",
    decisions:"blueprint/atomic/decisions.json", audit:"blueprint/evidence/complete-source-audit.json",
    manifest:"blueprint/atomic/manifest.json", references:"blueprint/math-references.json"
  };
  const documents = Object.fromEntries(Object.entries(paths).map(([k,p]) => [k, JSON.parse(read(p))]));
  const old = clone(documents), live = new Map(documents.milestones.nodes.map(n => [n.id,n]));
  const catalogue = new Map(documents.catalogue.nodes.map(n => [n.id,n]));
  const generated = new Set(["sources","mathReferences","mathContext","mathReferenceNote"]);
  function pyJSON(value) {
    if (Array.isArray(value)) return "[" + value.map(pyJSON).join(", ") + "]";
    if (value !== null && typeof value === "object")
      return "{" + Object.keys(value).sort().map(k => JSON.stringify(k) + ": " + pyJSON(value[k])).join(", ") + "}";
    return JSON.stringify(value);
  }
  const digest = node => sha256(pyJSON(Object.fromEntries(Object.entries(node).filter(([k]) => !generated.has(k)))));
  const ordinaryPath = accepted.ordinary?.report_path ?? "";
  const paperPath = accepted.face?.report_path ?? "";
  const genericPath = "blueprint/evidence/native-disc-face-preglue-accepted.json";
  const substitutions = {
    "{ORDINARY_ACCEPTANCE_PATH}":ordinaryPath.replace(/^blueprint\//,""),
    "{PAPER_ACCEPTANCE_PATH}":paperPath.replace(/^blueprint\//,""),
    "{GENERIC_ACCEPTANCE_PATH}":genericPath.replace(/^blueprint\//,"")
  };
  const substitute = text => Object.entries(substitutions).reduce((s,[a,b]) => s.replaceAll(a,b), text);
  const out = {}, histories = {};
  for (const group of groups) {
    const groupIds = edits.independent_groups[group].actions;
    histories[group] = {
      schema:"jain-04dd-action-before/v1", source_commit:input.target_commit, group,
      nodes:groupIds.map(id => clone(live.get(id))),
      activeContracts:Object.fromEntries(groupIds.map(id => [id,clone(documents.audit.activeContracts[id])])),
      mathReferences:Object.fromEntries(groupIds.map(id => [id,clone(documents.references.nodes[id])]))
    };
  }
  for (const patch of patches) {
    const current = live.get(patch.id);
    if (!current || !same(current, patch.expected_before) || !same(current, catalogue.get(patch.id)))
      fail("Concurrent change to the owned action requires review: " + patch.id);
    if (documents.audit.activeContracts[patch.id].nodeSha256 !== digest(current))
      fail("Existing source-audit binding mismatch: " + patch.id);
    Object.assign(current, clone(patch.set), {evidence:substitute(patch.set.evidence)});
    const catIndex = documents.catalogue.nodes.findIndex(n => n.id === patch.id);
    documents.catalogue.nodes[catIndex] = clone(current);
    documents.audit.activeContracts[patch.id] = {
      nodeSha256:digest(current), reviewBasis:[patch.basis], sourceChecks:clone(patch.sourceChecks)
    };
    documents.references.nodes[patch.id].note =
      patch.mathReferenceNote + " Accepted exact-source evidence: " +
      (patch.id === "face-pregluing" ? paperPath : ordinaryPath).replace(/^blueprint\//,"") + ".";
  }
  const statusCounts = () => documents.milestones.nodes.reduce((a,n) => (a[n.status]=(a[n.status]??0)+1,a),{});
  const edges = () => documents.milestones.nodes.reduce((a,n) => a+n.needs.length,0);
  const beforeCounts = old.milestones.nodes.reduce((a,n) => (a[n.status]=(a[n.status]??0)+1,a),{});
  const beforeEdges = old.milestones.nodes.reduce((a,n) => a+n.needs.length,0);

  if (groups.includes("face")) {
    if (input.gates.face.face_edge_removal_approved !== true)
      fail("The single raw-face dependency correction has not been reviewed.");
    const d = documents.decisions.nodes["face-list"];
    if (d.reason !== edits.edge.decision_reason_before)
      fail("Concurrent face-list relevance decision requires review.");
    d.reason = edits.edge.decision_reason_after;
    const frozenPath="blueprint/frozen.json", layoutPath="blueprint/frozen_layout.json",
      lockPath="blueprint/frozen.lock.json";
    const frozen=JSON.parse(read(frozenPath)), layout=JSON.parse(read(layoutPath)), lock=JSON.parse(read(lockPath));
    for (const [p,h] of Object.entries(lock.files))
      if (sha256(read("blueprint/"+p)) !== h) fail("Current frozen lock mismatch: "+p);
    const frozenBefore=clone(frozen), layoutBefore=clone(layout);
    const fn=frozen.nodes.find(n=>n.id==="face-pregluing");
    if (!fn || !same(fn.needs, ["face-list","round-minimal-disc-charts"]))
      fail("Concurrent frozen raw-face dependencies require review.");
    fn.needs=["round-minimal-disc-charts"];
    const localTag = t => t?.split("}").at(-1);
    let found=0;
    function removeEdge(node) {
      if (!node.children) return;
      for (let i=node.children.length-1;i>=0;i--) {
        const c=node.children[i];
        const isTarget=localTag(c.tag)==="g"&&c.children?.some(t=>localTag(t.tag)==="title"&&t.text===edits.edge.title);
        if (isTarget) {
          if (c.attributes?.id!==edits.edge.layout_id) fail("Unexpected edge identity.");
          node.children.splice(i,1); found++;
        } else removeEdge(c);
      }
    }
    removeEdge(layout);
    if (found!==1) fail("The frozen graph must contain exactly the reviewed single edge.");
    for (let i=0;i<frozen.nodes.length;i++)
      if (frozen.nodes[i].id!=="face-pregluing"&&!same(frozen.nodes[i],frozenBefore.nodes[i]))
        fail("An unrelated frozen node changed.");
    const flattened=node=>[node,...(node.children??[]).flatMap(flattened)];
    const oldGroups=flattened(layoutBefore).filter(n=>localTag(n.tag)==="g"&&n.attributes?.id!==edits.edge.layout_id);
    const newGroups=flattened(layout).filter(n=>localTag(n.tag)==="g");
    const oldLeafGroups=oldGroups.filter(n=>n.attributes?.class==="node"||n.attributes?.class==="edge");
    const newLeafGroups=newGroups.filter(n=>n.attributes?.class==="node"||n.attributes?.class==="edge");
    if (!same(oldLeafGroups,newLeafGroups)) fail("A retained frozen node or edge object changed.");
    if (frozen.nodes.length!==lock.nodes||edges()!==beforeEdges-1)
      fail("Unexpected raw-face graph change.");
    out[frozenPath]=json(frozen); out[layoutPath]=json(layout);
    lock.edges=edges();
    lock.files["frozen.json"]=sha256(out[frozenPath]);
    lock.files["frozen_layout.json"]=sha256(out[layoutPath]);
    lock.reason += "\n\nReviewed complete-carrier raw pregluing constructs every original ordinary/local-trine face without invoking face classification. Remove only face-list -> face-pregluing; face-list remains a prerequisite of strip-gluing. The original task authorizes paper-corresponding formalization and necessary fixes. Preserve all node positions, panel geometry and every other edge object. Accepted exact-source evidence: "+paperPath+".";
    out[lockPath]=json(lock);
    histories.face.removedDependency=["face-list","face-pregluing"];
    histories.face.previousFaceListDecision=clone(old.decisions.nodes["face-list"]);
    histories.face.previousFrozenLock=JSON.parse(read(lockPath));
  }

  for (const n of documents.milestones.nodes) {
    if (n.status==="proved"&&n.needs.some(id=>live.get(id)?.status!=="proved"))
      fail("An action would become Proved with an unfinished prerequisite: "+n.id);
    if (n.status==="conditional"&&n.needs.every(id=>live.get(id)?.status==="proved"))
      fail("A separate conditional action now requires its owner's review: "+n.id);
    if (!selectedIds.has(n.id)&&!same(n,old.milestones.nodes.find(x=>x.id===n.id)))
      fail("Unrelated action changed: "+n.id);
  }
  const reachable=new Set();
  function visit(id) {if(reachable.has(id))return;const n=live.get(id);if(!n)fail("Missing prerequisite "+id);reachable.add(id);n.needs.forEach(visit);}
  visit(documents.milestones.meta.proofRoot);
  if (reachable.size!==live.size) fail("The active target prerequisite closure changed.");
  for (const [p,h] of Object.entries(selectedHashes)) {
    const existing=documents.audit.sourceSha256[p];
    if (existing&&existing!==h) fail("An existing exact source hash conflicts: "+p);
    documents.audit.sourceSha256[p]=h;
  }

  for (const group of groups) {
    const gate=accepted[group], ids=edits.independent_groups[group].actions,
      key=group==="face"?edits.contributionKeys.face:edits.contributionKeys.ordinary;
    if (documents.audit[key]||documents.manifest[key]||documents.catalogue.sourceEvidence[key])
      fail("Contribution already recorded; do not overwrite it: "+key);
    const evidence = {
      date:input.review_date, actions:ids, proofSourceCommit:gate.proof_source_commit,
      verification:gate.report_path, acceptanceSha256:gate.report_sha256,
      compilerRun:gate.run_id, freshRoots:gate.fresh_roots,
      implementationOrigins:gate.implementation_origins, requiredPublicHeads:gate.required_public_heads,
      statusesBefore:Object.fromEntries(ids.map(id=>[id,"open"])),
      statusesAfter:Object.fromEntries(ids.map(id=>[id,"proved"])),
      statementsAndAssumptionsUnchanged:true, integrationBaseMain:input.target_commit,
      previousRecords:edits.history_paths[group].replace(/^blueprint\//,""),
      previousRecordsSha256:sha256(json(histories[group])),
      removedArrows:group==="face"?[["face-list","face-pregluing"]]:[],
      verificationBoundary:group==="face"
        ? "Actual raw original-carrier construction only; downstream residual/correction/class surgery/collar/full-building actions are unchanged."
        : "Seven applications to the same original coherent ordinary family and complete carrier, including the empty stage; no separate collar or corrected-index promotion."
    };
    documents.audit[key]=clone(evidence); documents.manifest[key]=clone(evidence);
    documents.catalogue.sourceEvidence[key]={
      ...clone(evidence),current:true,
      records:clone(edits.implementation_support_records.filter(r=>group==="ordinary"
        ?r.path.startsWith("JainFirst/Pairwise/"):r.path.startsWith("JainFirst/Native/")))
    };
    documents.audit.reviewFiles[gate.report_path.replace(/^blueprint\//,"")]=gate.report_sha256;
    out[edits.history_paths[group]]=json(histories[group]);
  }
  if (groups.includes("face"))
    documents.audit.reviewFiles[edits.generic_acceptance.path.slice("blueprint/".length)]=edits.generic_acceptance.sha256;
  documents.audit.activeNodeCount=live.size; documents.audit.activeEdgeCount=edges();
  documents.audit.statusCounts=statusCounts();
  documents.manifest.counts.activeActions=live.size; documents.manifest.counts.dependencyArrows=edges();
  for (const [name,path] of Object.entries(paths))
    if (!same(documents[name],old[name])) out[path]=json(documents[name]);

  let readme=read("blueprint/README.md");
  const countPattern=/The current graph contains \d+ actions and \d+ arrows: \d+ Formalized, \d+ Open and \d+ Conditional\./;
  if ((readme.match(new RegExp(countPattern.source,"g"))??[]).length!==1)
    fail("The README live-count sentence requires review.");
  const counts=statusCounts();
  readme=readme.replace(countPattern,`The current graph contains ${live.size} actions and ${edges()} arrows: ${counts.proved??0} Formalized, ${counts.open??0} Open and ${counts.conditional??0} Conditional.`);
  const additions=[];
  if (groups.includes("ordinary")) additions.push(
    "## The original coherent ordinary-stage corrections\n\n"+
    "Seven exact applications are Formalized for the same once-selected coherent family: physical equation, smooth native recovery, finite original energy, eventual nonstationarity, original signed class addition, exact eventual total-energy addition and convergence of every physical spatial chart derivative. The original datum, weight, frames, offset, zeros, full chords and complete carrier, including the empty stage, are retained. One common later neck handles nonstationarity, class and energy; no neck-parameter derivative or collar is asserted. "+
    `[Accepted evidence](${ordinaryPath.replace(/^blueprint\//,"")}).\n\n`);
  if (groups.includes("face")) additions.push(
    "## Actual minimal-disc pregluing on the original paper carriers\n\n"+
    "The raw face-pregluing action is Formalized by the explicit cutoff-Cayley insertion and the original Hamiltonian flow, with complete native-square maps, smooth physical restrictions, original full ordered ends and branes, exact exterior chord tails and the same marked-disc core. The construction covers the entire original stationary-bubble sum, every ordinary stage including the empty stage, and both full fibres of the same selected local trine datum. A separately retained critical configuration keeps its literal disc without reselection. Only the unused face-classification input to this universal construction is removed; residuals, correction, class surgery, collars and full-building convergence remain separate. "+
    `[Accepted paper-carrier evidence](${paperPath.replace(/^blueprint\//,"")}) and [generic construction](${genericPath.replace(/^blueprint\//,"")}).\n\n`);
  const firstSection=readme.indexOf("\n## ");
  if(firstSection<0)fail("README insertion point missing.");
  readme=readme.slice(0,firstSection+1)+additions.join("")+readme.slice(firstSection+1);
  out["blueprint/README.md"]=readme;

  let coordination=read("blueprint/coordination.md");
  const prefixes={face:"Active Codex actual minimal-disc preglue lane (session `04dd`",ordinary:"Active Codex ordinary coherent physical-applications lane (6 Dec, session `04dd`"};
  const lines=coordination.split("\n");
  for (const group of groups) {
    const indexes=lines.flatMap((line,i)=>line.startsWith(prefixes[group])?[i]:[]);
    if(indexes.length!==1)fail("The selected session claim is missing or ambiguous: "+group);
    const gate=accepted[group];
    lines[indexes[0]] = group==="face"
      ? `Completed Codex actual minimal-disc preglue lane (session \`04dd\`): RELEASED \`face-pregluing\` after exact source \`${gate.proof_source_commit}\`, strict run ${gate.run_id}, exhaustive four-origin/62-public-head audit, independent artifact review and full original-carrier contract review. The accepted generic construction is \`cf710d3af9bc60c29540c1d7a9389e6eb9c5884b\`. Evidence: \`${gate.report_path}\`. The single unused face-list input is removed with every frozen node position and other edge object preserved. Full original stationary faces, ordinary stages including the empty stage, selected trine fibres and retained marked discs are covered. Residuals, corrected solutions, class surgery, collars and full-building convergence remain separate. This release changes no other lane's claim.`
      : `Completed Codex ordinary coherent physical-applications lane (session \`04dd\`): RELEASED exactly ${edits.independent_groups.ordinary.actions.map(id=>"\`"+id+"\`").join(", ")} after exact source \`${gate.proof_source_commit}\`, strict run ${gate.run_id}, both exhaustive actual-origin audits, 18 public heads, independent artifact review and full-contract review. Evidence: \`${gate.report_path}\`. All seven conclusions concern the same K.toGeneral.nativeStrip and its literal original map, retaining the complete original carrier including the empty stage. No replacement family, disc, packet, weight, frame or recovery is selected. Other agents' native continuity/index, injectivity, local fullness, coefficients, cylindrical and collar claims remain untouched.`;
  }
  out["blueprint/coordination.md"]=lines.join("\n");
  if (!groups.includes("face")&&["blueprint/frozen.json","blueprint/frozen_layout.json","blueprint/frozen.lock.json","blueprint/atomic/decisions.json"].some(p=>p in out))
    fail("Ordinary-only status updates must not touch graph/layout files.");
  return {files:out,summary:{groups,target_commit:input.target_commit,changedActions:[...selectedIds],
    before:{nodes:old.milestones.nodes.length,edges:beforeEdges,statusCounts:beforeCounts},
    after:{nodes:live.size,edges:edges(),statusCounts:counts},builder_required:true,
    builder_commit:"b8193e795003cc6245a5eb36e9db9ed0b03befdc",generated_outputs_written:false}};
}
