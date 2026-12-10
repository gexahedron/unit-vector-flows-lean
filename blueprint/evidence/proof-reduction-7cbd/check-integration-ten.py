#!/usr/bin/env python3
"""Independent ten-action integration check, reconstructed after executor loss.
No PASS file is emitted until all graph, contract and source checks succeed.
Run: python check-integration-ten.py checkout output-directory accepted-merge-baseline
"""
import collections
import hashlib
import json
import subprocess
import sys
from pathlib import Path

REPO = Path(sys.argv[1] if len(sys.argv)>1 else "/tmp/jain-simplify-7cbd")
OUT = Path(sys.argv[2] if len(sys.argv)>2 else "/tmp/jain-7cbd-external-recovered")
HISTORICAL = "57721fb0fd8483fda57451baae12a994f5db7b20"
ORIGINAL = "80916e15e17f9cc73a478479c25a09e7954d1329"
assert len(sys.argv)>3, "Supply the independently accepted PR282 merge baseline explicitly"
BASE = sys.argv[3]
PUBLICATION_BASE = "a40020929e8b19a92a1dfdb6c37bc96179a9a3e1"
assert len(BASE)==40 and all(c in "0123456789abcdef" for c in BASE)
assert BASE != ORIGINAL, "The ten-action review requires the accepted new topology source baseline"
RECEIPT_PATH = "blueprint/evidence/proof-reduction-7cbd/continuation-topology-independent-receipt-review.md"
RECEIPT_SHA256 = "667d8980892253886457a44994622f0f4aa453e679344463eed140963badb5c2"
NEW_SOURCE = "JainFirst/Unconditional/ContinuationIndexOneTopology/Openness.lean"
NEW_AUDIT = "JainFirst/Unconditional/ContinuationIndexOneTopology/Audit.lean"
EXPECTED_SOURCE_SHA256 = "2088b28e9a27307008297a48d878634ad71c930960c11c901524823f12d9ebaa"
EXPECTED_AUDIT_SHA256 = "6f4b1b1ef86d8b5aba329e96bb876358c0a12a4c0b0a3f684e0cc849de6e5318"
EXPECTED = {
 "continuation-maps--breaking-coherent-corrections",
 "continuation-maps--breaking-phase-slice",
 "continuation-maps--unbroken-limit-convergence",
 "cylindrical-comparison",
 "cylindrical-comparison--identify-triangular-complex",
 "face-pregluing--disc-coherent-corrections",
 "vertex-zero",
 "continuation-analysis--identity-face-regularity",
 "continuation-analysis--parameter-universal-onto",
 "continuation-maps--one-dimensional-compactification"
}
def git_bytes(path):
    return subprocess.check_output(["git","show",f"{BASE}:{path}"],cwd=REPO)
def before(path):
    return json.loads(git_bytes(path))
def current(path):
    return json.loads((REPO/path).read_text())
def sha(data):
    return hashlib.sha256(data).hexdigest()
def indexed(doc):
    return {n["id"]:n for n in doc["nodes"]}
def counts(nodes):
    return {"nodes":len(nodes),**{s:sum(n["status"]==s for n in nodes.values())
                               for s in ("proved","open","conditional")}}

old_doc=before("blueprint/milestones.json")
new_doc=current("blueprint/milestones.json")
old,new=indexed(old_doc),indexed(new_doc)
historical=indexed(json.loads(subprocess.check_output(["git","show",f"{ORIGINAL}:blueprint/milestones.json"],cwd=REPO)))
assert old == historical, "Accepted topology source baseline changed peer-approved original action contracts"
pre_peer=indexed(json.loads(subprocess.check_output(["git","show",f"{HISTORICAL}:blueprint/milestones.json"],cwd=REPO)))
assert set(pre_peer)==set(historical)
peer_changed={i for i in historical if historical[i]!=pre_peer[i]}
assert peer_changed=={"continuation-homotopies--end-breaking-preglue"}
peer_id=next(iter(peer_changed))
peer_fields={k for k in set(historical[peer_id])|set(pre_peer[peer_id]) if historical[peer_id].get(k)!=pre_peer[peer_id].get(k)}
assert peer_fields=={"files","needs","evidence","status"}
assert pre_peer[peer_id]["status"]=="open" and historical[peer_id]["status"]=="proved"
assert new[peer_id]==historical[peer_id], "Peer closure was changed by simplification"
assert RECEIPT_SHA256 != "PENDING_INDEPENDENT_ACCEPTANCE", "Fresh artifact acceptance has not yet been bound"
assert sha((REPO/RECEIPT_PATH).read_bytes()) == RECEIPT_SHA256
assert sha((REPO/NEW_SOURCE).read_bytes()) == EXPECTED_SOURCE_SHA256
assert sha((REPO/NEW_AUDIT).read_bytes()) == EXPECTED_AUDIT_SHA256
source_delta=subprocess.check_output(["git","diff","--name-only",ORIGINAL,BASE,"--","JainFirst","JainFirst.lean","lean-toolchain","lake-manifest.json","lakefile.toml"],cwd=REPO,text=True).splitlines()
assert set(source_delta)=={NEW_SOURCE,NEW_AUDIT}, ("Unaccepted source/pin difference in merged baseline",source_delta)
spec=current("blueprint/evidence/proof-reduction-7cbd/spec.json")
migration=current("blueprint/evidence/proof-reduction-7cbd/migration.json")
retired=set(old)-set(new)
assert retired==EXPECTED==set(spec["retirements"])
assert not set(new)-set(old)
assert counts(old)=={"nodes":688,"proved":606,"open":78,"conditional":4}
assert counts(new)=={"nodes":678,"proved":606,"open":72,"conditional":0}

def ancestors(nodes):
    memo={}
    visiting=set()
    def visit(i):
        if i in memo: return memo[i]
        assert i in nodes,("dangling dependency",i)
        assert i not in visiting,("cycle",i)
        visiting.add(i)
        result=set()
        for d in nodes[i].get("needs",[]):
            result.add(d)
            result.update(visit(d))
        visiting.remove(i)
        memo[i]=result
        return result
    for i in nodes: visit(i)
    return memo
old_anc,new_anc=ancestors(old),ancestors(new)
for i in new:
    assert new_anc[i]==old_anc[i]-retired,("changed surviving ancestor set",i)
assert new_anc["target"]|{"target"}==set(new)

changed=[]
for i in new:
    fields=sorted(k for k in set(old[i])|set(new[i])
                  if old[i].get(k)!=new[i].get(k))
    if fields:
        assert set(fields)<={"needs","evidence"},(i,fields)
        assert new[i]["evidence"].startswith(old[i]["evidence"]),i
        changed.append({"id":i,"fields":fields,"needs":new[i].get("needs",[])})
assert len(changed)==18
for i in ["transverse-test-image--independent-weighted-map", "cylindrical-comparison--comparison-chain-maps"]:
    assert old[i]["status"] == new[i]["status"] == "open"
assert old["continuation-maps--one-dimensional-compactification"]["needs"] == ["continuation-maps--breaking-coverage"]
assert spec["retirements"]["continuation-maps--one-dimensional-compactification"]["suppliers"] == ["continuation-maps--breaking-coverage"]
assert {x["id"] for x in changed}==set(migration["changedConsumers"])
for i in retired:
    assert old[i]["status"]==spec["retirements"][i]["status"]

history=current("blueprint/atomic/history/proof-reduction-7cbd-before.json")
hn=indexed(history)
assert set(hn)==retired|{x["id"] for x in changed}
for i,n in hn.items():
    assert n==old[i],("nonverbatim history",i)
cat_old=indexed(before("blueprint/atomic/catalogue.json"))
cat_new=indexed(current("blueprint/atomic/catalogue.json"))
assert set(cat_old)==set(cat_new)
for i in retired:
    assert cat_new[i]==old[i],("retired original not preserved",i)
for i in cat_new:
    if i not in hn:
        assert cat_new[i]==cat_old[i],("unrelated catalogue mutation",i)
decisions=current("blueprint/atomic/decisions.json")["nodes"]
assert all(decisions[i]["action"]=="preserve-only" for i in retired)
assert all((REPO/spec["retirements"][i]["review"]).is_file() for i in retired)

inherited=new_doc["meta"]["proofReduction7cbd"]["inheritedConditionalPremises"]
expected_inherited=[]
targets={
 "continuation-maps--breaking-phase-slice":{
  "continuation-maps--breaking-equation-continuity":"continuation-maps--breaking-equation-continuity"},
 "vertex-zero":{"pair-square--local-height-curvature":"target"},
 "continuation-analysis--identity-face-regularity":{
  "continuation-analysis--parameter-sections":"continuation-analysis--parameter-sections"},
 "continuation-analysis--parameter-universal-onto":{
  "continuation-analysis--parameter-sections":"continuation-analysis--parameter-sections",
  "continuation-analysis--parameter-fredholm":"continuation-analysis--parameter-fredholm"}
}
for source,ts in targets.items():
    conditions=old[source]["conditionalOn"]
    assert len(conditions)==len(ts)
    for c in conditions:
        target=ts[c["node"]]
        premise=c["hypothesis"]
        assert premise in new[target]["evidence"],("missing active full premise",source,target)
        assert new[c["node"]]["status"]=="open",("original producer not open",source,c["node"])
        expected_inherited.append({"source":source,"target":target,
                                   "producer":c["node"],"hypothesis":premise})
key=lambda x:(x["source"],x["target"],x["hypothesis"])
assert len(expected_inherited)==5
assert sorted(inherited,key=key)==sorted(expected_inherited,key=key)
assert sorted(migration["verbatimInheritedConditionalPremises"],key=key)==sorted(expected_inherited,key=key)
assert not [n for n in new.values() if n["status"]=="conditional"]
section_evidence=new["continuation-analysis--parameter-sections"]["evidence"]
fredholm_evidence=new["continuation-analysis--parameter-fredholm"]["evidence"]
for token in ["retainedMovingSection_at_regularMember","RetainedMovingCoefficientPacket.sectionMap",
              "moving_section_realizes","moving_section_jointAtCenter",
              "moving_stateDerivative_native","moving_coefficient_freeze"]:
    assert token in section_evidence,("missing same-packet binding",token)
assert "RetainedMovingCoefficientPacket.sectionMap" in fredholm_evidence
assert "section_onto_of_geometricFredholm" in fredholm_evidence

audit_old=before("blueprint/evidence/complete-source-audit.json")
audit_new=current("blueprint/evidence/complete-source-audit.json")
assert set(audit_new["activeContracts"])==set(new)
assert audit_new["activeNodeCount"]==len(new)
assert audit_new["statusCounts"]=={k:v for k,v in counts(new).items() if k!="nodes"}
for i in retired:
    assert history["sourceAuditContracts"][i]==audit_old["activeContracts"][i]
frozen=indexed(current("blueprint/frozen.json"))
assert set(frozen)==set(new)
for i in new:
    assert frozen[i]["needs"]==new[i]["needs"],("frozen needs mismatch",i)
refs=current("blueprint/math-references.json")["nodes"]
assert set(refs)==set(new)

source_checks=[]
unique_sources={}
for consumer,bindings in migration["sourceChecks"].items():
    assert consumer in new
    for b in bindings:
        path=b["path"]
        data=(REPO/path).read_bytes()
        line=b["line"]
        assert b["declaration"] in data.decode().splitlines()[line-1],("line mismatch",path,line)
        assert data==git_bytes(path),("source changed",path)
        if path == NEW_SOURCE:
            assert b["declaration"] in {"isOpen_hasRetainedIndexOneMap", "indexOneFibre_locallyReal", "indexOneFibre_secondCountable"}
            assert "pending" not in b["role"].lower()
            assert "final independent receipt acceptance required" not in b["role"]
        else:
            assert b["role"].startswith("accepted ingredient")
        source_checks.append({"consumer":consumer,"path":path,
                              "declaration":b["declaration"],"line":line})
        unique_sources[path]={"sha256":sha(data),"matchesBaselineBytes":True}
for path,digest in migration["reviewSha256"].items():
    assert sha((REPO/path).read_bytes())==digest,("stale review hash",path)
lean_changes=subprocess.check_output(
 ["git","diff","--name-only",PUBLICATION_BASE,"--","JainFirst","JainFirst.lean","lean-toolchain","lake-manifest.json","lakefile.toml"],
 cwd=REPO,text=True).splitlines()
assert not lean_changes,lean_changes
metadata=[
 "blueprint/milestones.json","blueprint/frozen.json","blueprint/frozen.lock.json",
 "blueprint/atomic/catalogue.json","blueprint/atomic/decisions.json",
 "blueprint/atomic/manifest.json","blueprint/atomic/history/proof-reduction-7cbd-before.json",
 "blueprint/evidence/complete-source-audit.json","blueprint/math-references.json",
 "blueprint/layout_areas.json","blueprint/frozen_layout.json",
 "blueprint/evidence/proof-reduction-7cbd/spec.json",
 "blueprint/evidence/proof-reduction-7cbd/migration.json",
 "blueprint/evidence/proof-reduction-7cbd/phase-inherited-certificate.json"
]
publication_compat=current("blueprint/evidence/proof-reduction-7cbd/publication-base-compatibility.json")
assert publication_compat["graphBaseline"] == BASE
assert publication_compat["publicationBase"] == PUBLICATION_BASE
publication_changes=[line.split("\t") for line in subprocess.check_output(
 ["git","diff","--name-status",BASE,PUBLICATION_BASE],cwd=REPO,text=True).splitlines()]
assert len(publication_changes)==107 and all(row[0]=="A" and len(row)==2 for row in publication_changes)
assert publication_changes==publication_compat["changes"]
publication_paths=[row[1] for row in publication_changes]
assert len([p for p in publication_paths if p.endswith(".lean")])==18
assert not subprocess.check_output(["git","diff","--name-only",PUBLICATION_BASE,"--",*publication_paths],cwd=REPO,text=True).splitlines()
for path in publication_compat["criticalPathsUnchanged"]:
    old_blob=subprocess.check_output(["git","rev-parse",f"{BASE}:{path}"],cwd=REPO).strip()
    new_blob=subprocess.check_output(["git","rev-parse",f"{PUBLICATION_BASE}:{path}"],cwd=REPO).strip()
    assert old_blob==new_blob,("Publication base changes existing critical blob",path)

packet=REPO/"blueprint/evidence/proof-reduction-7cbd/topology-receipt"
allowed={"public-types.json","actual-origin-axioms.json","full-public-types.md",
         "small-artifact-provenance.json","public-acceptance-summary.json"}
assert {p.name for p in packet.iterdir()}==allowed and all(p.is_file() for p in packet.iterdir())
expected_packet_hashes={
 "public-types.json":"17cdb1c05962ead9d3fa7eeaf49afce8e179a79b92311360873812abc9176fd4",
 "actual-origin-axioms.json":"0c4490884799f89d464a1ba76acbf3a33f0ba18a4ae9b356b6c8da13f9c2cdad",
 "full-public-types.md":"5212a2703af8252c9346f4a129a12ea096d8306a1eb650aee566e06b8b66de22",
 "small-artifact-provenance.json":"7f40def5600eb6b7f10e765eeb4bc5ff49c88bd6ea61ec7febf0965129c27cbc",
 "public-acceptance-summary.json":"031dfd97e59ed00def887c23f77a095b7db892b88161f8b4597a5708768cba0b"}
for name,digest in expected_packet_hashes.items():
    assert sha((packet/name).read_bytes())==digest
public_summary=json.loads((packet/"public-acceptance-summary.json").read_text())
assert public_summary["kind"]=="public-derived-verification-summary" and public_summary["decision"]=="PASS"
assert public_summary["reviewProvenance"]=={
 "inspectedOriginalReviewSha256":"78577b32a0ba5eb624ae3c861cfc2db198ea2344c2ad13a2884a0ee8ac3b2fbe",
 "originalReviewIncludedInThisPacket":False,"originalRecordsReviewedLocally":True}
assert all(public_summary["publication"][k] is False for k in ["rawLogsIncluded","rawCompilerRecordsIncluded","rawCheckpointArchivesIncluded","providerOrEnvironmentMetadataIncluded"])
assert public_summary["publication"]["pureProofOutputsPreservedVerbatim"] and public_summary["publication"]["thisSummaryIsDerived"]
for path,entry in public_summary["proofOutputs"].items():
    b=(REPO/path).read_bytes()
    assert sha(b)==entry["sha256"] and len(b)==entry["bytes"] and entry["preservedVerbatim"]
for path,digest in public_summary["sourceFilesSha256"].items():
    assert sha((REPO/path).read_bytes())==digest
public_types=json.loads((packet/"public-types.json").read_text())
origin=json.loads((packet/"actual-origin-axioms.json").read_text())
assert len(public_types)==3 and len(origin["declarations"])==9
assert origin["origin"]["private"]==5
assert set(origin["origin"]["distinct_axioms"])=={"Classical.choice","Quot.sound","propext"}
assert all(set(row["axioms"])<={"Classical.choice","Quot.sound","propext"} for row in origin["declarations"])
for name in ["fresh-job-48640393013.log","fresh-run-provenance.json"]:
    assert not (packet.parent/name).exists()
assert not (packet.parent/"paper/final-build.txt").exists()

# The original successful paper build has its original 679-binding provenance.
# Its identical PDF is separately revalidated against the final 678 bindings.
paper_dir=packet.parent/"paper"
paper_build=json.loads((paper_dir/"build-provenance.json").read_text())
paper_integration=json.loads((paper_dir/"integration-reference-validation.json").read_text())
expected_tex="b9d30b20a53eacae5590d3f79ac821c6db4243016da343b9ebfdad45f75b150e"
expected_pdf="977e186199badde35e02b8d1995171f1ee1a59ab7b4f88e197024d8360de609f"
assert sha((REPO/"paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex").read_bytes())==expected_tex
assert sha((REPO/"paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf").read_bytes())==expected_pdf
assert paper_build["baseline"]==HISTORICAL and paper_build["activeBindings"]==679
assert paper_build["exitCode"]==0 and paper_build["pages"]==66
assert paper_build["oldLabelCount"]==paper_build["newLabelCount"]==78
assert paper_build["allOldLabelsPreserved"] and not paper_build["numberingChanges"]
assert not paper_build["revisedOverfullBoxesPt"] and not paper_build["spansOutsidePage"]
assert paper_integration["decision"]=="PASS" and paper_integration["integrationBaseline"]==BASE
assert paper_integration["originalSuccessfulBuildBaseline"]==HISTORICAL
assert paper_integration["originalSuccessfulBuildActiveBindings"]==679
assert paper_integration["originalSuccessfulBuildReceiptSha256"]==sha((paper_dir/"build-provenance.json").read_bytes())
assert paper_integration["activeBindings"]==678
assert paper_integration["allSurvivingNodeBindingsUnchanged"] and paper_integration["externalSourcesAndReferencesUnchanged"]
assert paper_integration["texSha256"]==paper_build["texSha256"]==expected_tex
assert paper_integration["pdfSha256"]==paper_build["pdfSha256"]==expected_pdf
assert paper_integration["finalReferencesSha256"]==sha((REPO/"blueprint/math-references.json").read_bytes())
assert paper_integration["milestonesSha256"]==sha((REPO/"blueprint/milestones.json").read_bytes())
assert paper_integration["manuscriptSearchCount"]==len(paper_integration["searches"])==88
assert all(row["matched"] and row["actualMatchesInReferenceRange"] for row in paper_integration["searches"])
paper_review={
 "decision":"PASS","texSha256":expected_tex,"pdfSha256":expected_pdf,
 "originalSuccessfulBuildBaseline":HISTORICAL,"originalSuccessfulBuildActiveBindings":679,
 "originalSuccessfulBuildReceiptSha256":sha((paper_dir/"build-provenance.json").read_bytes()),
 "finalIntegrationBaseline":BASE,"finalActiveBindings":678,
 "finalReferenceValidationSha256":sha((paper_dir/"integration-reference-validation.json").read_bytes()),
 "finalReferencesSha256":paper_integration["finalReferencesSha256"],
 "all88CurrentManuscriptSearchRecordsMatch":True,"all78LabelsPreserved":True,
 "pages":66,"overfullBoxes":0,"outsidePageSpans":0,
 "noNewTexCompilationClaimed":True,"visualReviewBySeparateReviewer":True
}

report={
 "review":"PASS","reviewDate":"2026-12-10","baseline":BASE,
 "publicationBase":PUBLICATION_BASE,
 "publicationBaseCompatibility":{"addedFiles":107,"addedLeanFiles":18,"allChangesAreAdditions":True,"allExistingBlobsUnchanged":True,"peerFilesPreserved":True,"recordSha256":sha((REPO/"blueprint/evidence/proof-reduction-7cbd/publication-base-compatibility.json").read_bytes())},
 "publicEvidenceScope":{"scope":"Filtered public mathematical evidence derived from original receipts inspected locally; published summaries are not byte-identical replacements for those original receipts.","originalReviewSha256":"78577b32a0ba5eb624ae3c861cfc2db198ea2344c2ad13a2884a0ee8ac3b2fbe","originalReviewPublished":False,"sourceContractReviewSha256":RECEIPT_SHA256,"allowedFilesSha256":expected_packet_hashes,"originalArtifactLinks":public_summary["originalArtifacts"],"rawRunnerEnvironmentOrProviderRecordsPublished":False,"pureProofOutputsPreservedVerbatim":True},
 "originalMathematicalBaseline":ORIGINAL,
 "historicalBaseline":HISTORICAL,
 "separatePeerClosure":{"id":peer_id,"fields":sorted(peer_fields),"from":"open","to":"proved","preservedExactly":True},
 "originalActionContractsUnchangedByAcceptedSourceMerge":True,
 "acceptedNewSourceFiles":source_delta,
 "acceptedTopologySourceSha256":EXPECTED_SOURCE_SHA256,
 "acceptedTopologyAuditSha256":EXPECTED_AUDIT_SHA256,
 "independentTopologyReceiptReview":{"path":RECEIPT_PATH,"sha256":RECEIPT_SHA256},
 "recovery":"Fresh independent check on reconstructed checkout; historical scratch PASS is not used as a substitute.",
 "reviewedCheckoutHead":subprocess.check_output(["git","rev-parse","HEAD"],cwd=REPO,text=True).strip(),
 "scope":"Independent semantic metadata, exact-source binding and mathematical-contract review; no new Lean compilation",
 "finalPaperArtifactReview":paper_review,
 "finalBlueprintHtmlSha256":sha((REPO/"blueprint/index.html").read_bytes()),
 "finalReadmeSha256":sha((packet.parent/"README.md").read_bytes()),
 "before":counts(old),"after":counts(new),"newActions":0,"statusPromotions":0,
 "retired":sorted(retired),"changedSurvivingNodes":changed,
 "allSurvivingAncestorsEqualOriginalMinusRetired":True,
 "allSurvivingNonEvidenceNonNeedsFieldsUnchanged":True,
 "allSurvivingEvidenceRetainsOriginalPrefix":True,
 "allOriginalRetiredAndChangedRecordsPreservedVerbatim":True,
 "unrelatedCatalogueRecordsUnchanged":True,
 "allActiveNodesRemainAncestorsOfTarget":True,
 "allFiveOriginalConditionalPremisesVerbatimInActiveEvidenceAndMeta":True,
 "inheritedConditionalPremises":expected_inherited,
 "allOriginalConditionalProducersRemainOpen":True,
 "sameLocalZeroAndPositivePacketBindingsPresent":True,
 "newSourceOrDependencyChanges":[],
 "sourceBindings":source_checks,"uniqueSourceHashes":unique_sources,
 "reviewDigestsVerified":migration["reviewSha256"],
 "metadataSha256":{p:sha((REPO/p).read_bytes()) for p in metadata}
}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/"integration-review-ten.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"result":"PASS","before":counts(old),"after":counts(new),
                 "changedConsumers":len(changed),"sourceBindings":len(source_checks),
                 "uniqueSources":len(unique_sources),
                 "report":str(OUT/"integration-review-ten.json")},indent=2))
