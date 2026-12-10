import json, hashlib, gzip, copy, collections, pathlib, stat, sys
ROOT=pathlib.Path(sys.argv[1])
OLD=pathlib.Path("/home/agent/jain-rawdisc-ea06/candidate-failure-48645453870-attempt-1/extracted")
E="docs/validation/disc-raw-full-convergence-ea06/"
TARGET="collar-coverage--disc-raw-full-convergence"
SECTION="discRawFullConvergenceEa06"
PATHS=["blueprint/milestones.json","blueprint/atomic/catalogue.json","blueprint/evidence/complete-source-audit.json"]
EXPECTED_OLD_GIT=["3b24c00408ffba1bd908a5692cf2422fd1c1278a","b2e65ca7ed0074494db542655d1c6e0333a7f4d3","5b485a25e3f237eb80a705e05ff019761f96b967"]
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def get(p):
 assert stat.S_ISREG(p.lstat().st_mode),str(p)
 b=p.read_bytes()
 return b,json.loads(b)
def action_hash(n):return sha(json.dumps({k:v for k,v in n.items() if k not in {"sources","mathReferences","mathContext","mathReferenceNote"}},ensure_ascii=False,sort_keys=True).encode())
old_raw=[];old=[];new_raw=[];new=[];identities=[]
for name,old_git in zip(PATHS,EXPECTED_OLD_GIT):
 b,v=get(OLD/"candidate"/name);assert git(b)==old_git
 old_raw.append(b);old.append(v)
 b,v=get(ROOT/name);new_raw.append(b);new.append(v)
 identities.append({"path":name,"bytes":len(b),"sha256":sha(b),"git_blob":git(b),"mode":format(stat.S_IMODE((ROOT/name).stat().st_mode),"04o")})
ad_raw,ad=get(OLD/"inputs/admission.json")
assert sha(ad_raw)=="bd4b5af4953ba4147ab52fac841b1a8f7604eaa6b4dbf2a97c37c9f3fcc9ddc8"
acc_raw,acc=get(OLD/"accepted-evidence"/(E+"original-contract-acceptance.json"))
assert sha(acc_raw)=="9876fe7e8adf38bf08f183bd948c9bd8826ea2ca0011d4c3afcf47be2d10b386"
proposal_raw,proposal=get(OLD/"inputs/proposal.json")
assert sha(proposal_raw)=="01f90cd21470249dd0cc6aa202b99d1611755d21833a80457feee6b739ff7f4f"
rb=(ROOT/(E+"full-packet-verification-report.json.gz")).read_bytes()
assert sha(rb)=="acc7d04ac73f15c14ca7d34e7124dc38c6493d700d41fdd21f44f4bd6403d364"
report_raw=gzip.decompress(rb)
assert len(report_raw)==11265291 and sha(report_raw)=="0d71333e7995fd0118b74430cb5151f179fa6119eaede3955805e8fca959760b"
report=json.loads(report_raw)
old_nodes={x["id"]:x for x in old[0]["nodes"]}; new_nodes={x["id"]:x for x in new[0]["nodes"]}
assert len(old_nodes)==len(old[0]["nodes"])==len(new_nodes)==len(new[0]["nodes"])==688
assert set(old_nodes)==set(new_nodes)
assert sum(len(x["needs"]) for x in new_nodes.values())==1696
assert dict(collections.Counter(x["status"] for x in new_nodes.values()))=={"proved":606,"open":77,"conditional":5}
old_target=old_nodes[TARGET]
assert action_hash(old_target)=="193b0b0a3eedc72fdcaf1d5ef16a78ad71bb46889eb688ce009be4f6f59c12df"
allowed={"status","files","evidence","conditionalOn"}
approved=proposal["proposed_after_acceptance"]
assert {k:v for k,v in approved.items() if k not in allowed}=={k:v for k,v in old_target.items() if k not in allowed}
expected=copy.deepcopy(old_target)
for k in allowed:expected[k]=copy.deepcopy(approved[k])
pending="Actual fresh compilation, complete evidence reconciliation and independent original-contract acceptance must be bound to this record before activation."
assert expected["evidence"].count(pending)==1
expected["evidence"]=expected["evidence"].replace(pending,"Accepted strict packet and complete provenance reconciliation: "+E+"full-packet-verification-report.json.gz; independent original-contract acceptance: "+E+"original-contract-acceptance.json.")
assert new_nodes[TARGET]==expected
assert action_hash(expected)=="d53b1314881a125740605041b851b96edd805b44c78976fb1ef38ffd30c47d1d"
assert [k for k in old_nodes if old_nodes[k]!=new_nodes[k]]==[TARGET]
changed_target_fields=sorted(k for k in set(expected)|set(old_target) if expected.get(k)!=old_target.get(k))
assert set(changed_target_fields)==allowed
for i in [0,1]:
 rev=copy.deepcopy(new[i])
 hits=[k for k,n in enumerate(rev["nodes"]) if n["id"]==TARGET]
 assert len(hits)==1 and rev["nodes"][hits[0]]==expected
 rev["nodes"][hits[0]]=copy.deepcopy(old_target)
 if i==1:
  section=rev["sourceEvidence"].pop(SECTION)
 assert rev==old[i],("non-target complete JSON value changed",PATHS[i])
sources=acc["source_sha256"]
assert len(sources)==10
assert all(report["pinned_git_sources"][p]["sha256"]==h for p,h in sources.items())
records=ad["records"]
expected_section={
 "action":TARGET,"statusChange":"open -> conditional","proofSourceCommit":report["proof_commit"],
 "controllerCommit":report["controller_commit"],"integrationBaseline":"80916e15e17f9cc73a478479c25a09e7954d1329",
 "renderBaseline":"80916e15e17f9cc73a478479c25a09e7954d1329",
 "successfulBaselineReportSha256":"d972431645e50fdce9368ed414e8e26d2e6e423bc9b61d5701a354697b1face7",
 "producerRun":report["hosted_run"],"producerAttempt":report["attempt"],"artifactId":report["github_artifact_id"],
 "outerZipSha256":report["outer_zip_sha256"],"rawArchiveSha256":report["archive_sha256"],
 "verification":records["full_packet_report"],"verificationInvocation":records["full_packet_invocation"],
 "originalContractAcceptance":records["original_contract_acceptance"],"finiteLedger":records["finite_ledger_report"],
 "freshRoots":10,"origins":9,"requiredPublicHeads":74,"contractCertificates":4,
 "actualDeclarations":167,"sourceSha256":sources,
 "statusCountsBefore":{"proved":606,"open":78,"conditional":4},
 "statusCountsAfter":{"proved":606,"open":77,"conditional":5},
 "conditionalOn":expected["conditionalOn"],"fullLabelledClassInputRemainsExplicit":True,
 "finiteEnergyDoesNotSupplyClass":True,"originalStatementAssumptionsAndFiveNeedsPreserved":True,
 "addedActions":[],"retiredActions":[],"arrowsAdded":0,"arrowsRemoved":0,
 "archivePreservation":{"path":"blueprint/archived.html","sha256":"2560fa8842fcf92956fb9cc8d51d1c3025059bad0c0bb6d0100b94afc7ed6a2f",
 "review":records["archive_preservation_review"],"scope":"Existing main already contains the reviewed peer retirement index; archive bytes and mode are unchanged."}}
assert section==expected_section
assert new[2][SECTION]==expected_section
assert new[2]["statusCounts"]=={"proved":606,"open":77,"conditional":5}
assert new[2]["activeNodeCount"]==688 and new[2]["activeEdgeCount"]==1696
assert len(old[2]["sourceSha256"])==3342 and len(new[2]["sourceSha256"])==3352
assert set(new[2]["sourceSha256"])-set(old[2]["sourceSha256"])==set(sources)
assert not set(sources)&set(old[2]["sourceSha256"])
assert all(new[2]["sourceSha256"][p]==h for p,h in sources.items())
assert set(new[2]["activeContracts"])==set(old[2]["activeContracts"])==set(new_nodes)
orv=old[2]["activeContracts"][TARGET]; nrv=new[2]["activeContracts"][TARGET]
assert orv["nodeSha256"]==action_hash(old_target) and nrv["nodeSha256"]==action_hash(expected)
assert nrv["reviewBasis"]==orv["reviewBasis"]+[records["original_contract_acceptance"]["path"],records["finite_ledger_report"]["path"]]
assert len(acc["source_checks"])==19
assert nrv["sourceChecks"]==orv["sourceChecks"]+acc["source_checks"]
expected_scope="Accepted same-family raw full-convergence deduction for the same selected local S and its full face carrier. All current ingredient checks and local recovery deductions are retained. Physical jets and the separately supplied full signed labelled class remain explicit; neither jets nor finite energy proves that class. Same P/W/C, full chords, both sides, node, marked representative and physical epsilon are retained. Ordinary-stage applications remain supporting sources only. No collar, injectivity, coverage or unconditional Jain theorem is inferred."
assert nrv["scope"]==expected_scope
t=copy.deepcopy(nrv)
t["nodeSha256"]=orv["nodeSha256"];t["reviewBasis"]=orv["reviewBasis"];t["sourceChecks"]=orv["sourceChecks"];t["scope"]=orv["scope"]
assert t==orv
rev=copy.deepcopy(new[2]);assert rev.pop(SECTION)==expected_section
rev["statusCounts"]=old[2]["statusCounts"];rev["activeContracts"][TARGET]=orv
for p,h in sources.items():assert rev["sourceSha256"].pop(p)==h
assert rev==old[2]
summary={
 "result":"complete-three-metadata-independent-review-passed",
 "metadata_files":identities,
 "old_target_sha256":action_hash(old_target),"new_target_sha256":action_hash(expected),
 "target_changed_fields":changed_target_fields,"target_needs":expected["needs"],
 "complete_active_nodes":688,"complete_edges":1696,"status_counts_before":{"proved":606,"open":78,"conditional":4},
 "status_counts_after":{"proved":606,"open":77,"conditional":5},
 "catalogue_node_count":len(new[1]["nodes"]),
 "non_target_milestone_catalogue_and_audit_values_recover_exactly":True,
 "active_contract_count":len(new[2]["activeContracts"]),"source_audit_before":3342,"source_audit_after":3352,
 "source_sha256_extension":sources,"source_checks_before":len(orv["sourceChecks"]),
 "source_checks_appended":len(acc["source_checks"]),"source_checks_after":len(nrv["sourceChecks"]),
 "complete_evidence_section":expected_section,
 "acceptance_sha256":sha(acc_raw),"full_report_sha256":sha(report_raw),"report_gzip_sha256":sha(rb),
 "actual_accepted_local_S_full_class_and_physical_jets_scope_preserved":True,
 "candidate_builder_or_proof_rerun_performed":False
}
print(json.dumps(summary,indent=2))
