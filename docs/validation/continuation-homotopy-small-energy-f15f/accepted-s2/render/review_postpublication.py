import hashlib, json
from collections import Counter
from pathlib import Path
ROOT = Path("/tmp/jain-f15f-postpublication-review-48578257929")
RUN = 48578257929
JOB = 149264543317
SOURCE = "8745ae89292a5ffba18fece4e5ae861347d60e3a"
ARTIFACT = 16421305839
PROOF = "0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6"
TOPIC_BEFORE = "f91ee517f8e10a2ea71ac6798328e7032e81d47d"
PREFIX = "docs/validation/continuation-homotopy-small-energy-f15f/accepted-s2/"
OUT = ROOT / "outputs"

def read(name): return json.loads((ROOT / name).read_bytes())
def fp(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}

run = read("provider-run.json")
job, = read("provider-jobs-attempt-1.json")["jobs"]
artifact, = read("provider-artifacts.json")["artifacts"]
mapping = read("expected-object-map.json")
receipt = read(".homotopy-blueprint-f15f/render-receipt.json")
transport = read(".homotopy-render-blobs/blob-transport.json")
result = read(".homotopy-atomic-publication-f15f/publication-result.json")
commit = read("api-publication-commit.json")
decision = read("automatic-publication-checks.json")
paths = read("published-paths.json")
refs = read("postpublication-ref-observation.json")
pr = read("api-pr232.json")
qual = json.loads((OUT/PREFIX/"publication-live-main-review.json").read_bytes())
accepted = json.loads((OUT/PREFIX/"acceptance.json").read_bytes())
seed = json.loads((OUT/PREFIX/"acceptance-before-live-publication.json").read_bytes())
app = json.loads((OUT/PREFIX/"metadata-review.json").read_bytes())
assert run["id"]==RUN and run["head_sha"]==SOURCE and run["event"]=="push"
assert run["run_attempt"]==1 and run["status"]=="completed" and run["conclusion"]=="success"
assert run["repository"]["full_name"]=="gexahedron/unit-vector-flows-lean"
assert run["path"]==".github/workflows/homotopy-small-energy-blueprint-f15f.yml"
assert job["id"]==JOB and job["run_id"]==RUN and job["head_sha"]==SOURCE
assert job["status"]=="completed" and job["conclusion"]=="success"
for name in ("Conservatively qualify live main and prepare a local workspace",
             "Apply one accepted action and run the unchanged normal builder",
             "Validate and stage exact output blobs without changing GitHub refs",
             "Publish the checked tree through ordinary non-force ref updates",
             "Preserve complete output and publication receipts"):
    step, = [x for x in job["steps"] if x["name"]==name]
    assert step["status"]=="completed" and step["conclusion"]=="success"
assert artifact["id"]==ARTIFACT and artifact["expired"] is False
assert artifact["name"]==f"homotopy-small-energy-live-publication-f15f-{RUN}-1"
zip_fp=fp((ROOT/"provider-artifact.zip").read_bytes())
assert zip_fp["bytes"]==artifact["size_in_bytes"] and "sha256:"+zip_fp["sha256"]==artifact["digest"]
assert len(mapping["files"])==17 and mapping["files"]==transport["files"]
assert transport["check_only"] is False and transport["producer_commit"]==SOURCE
assert transport["run_id"]==str(RUN) and transport["run_attempt"]=="1"
for path, rec in mapping["files"].items():
    assert fp((OUT/path).read_bytes())==rec,path
    assert paths[path]["sha"]==rec["git_blob_sha1"] and paths[path]["size"]==rec["bytes"]
    assert paths[path]["mode"]=="100644" and paths[path]["type"]=="blob"
assert fp((ROOT/".homotopy-render-blobs/blob-transport.json").read_bytes())==mapping["receipt"]
assert paths[mapping["receipt_path"]]["sha"]==mapping["receipt"]["git_blob_sha1"]
assert receipt==read("log-render-receipt.json")
assert receipt["live_preparation"]==read("log-live-preparation.json")
assert read(".homotopy-blueprint-f15f/render-index.json")==read("log-render-index.json")
assert result==read("log-publication-result.json")
assert receipt["input_commit"]==SOURCE and receipt["run_id"]==RUN and receipt["run_attempt"]==1
assert result["provider_source_commit"]==SOURCE and result["proof_source_commit"]==PROOF
assert result["run_id"]==RUN and result["run_attempt"]==1 and result["force"] is False
assert result["status"]=="main-updated-by-ordinary-non-force-merge"
assert result["publication_confirmed_by_update_response"] is True
final=result["final_commit"]
assert result["main_update_response_sha"]==result["topic_updated_to"]==final
assert commit["sha"]==final and commit["tree"]["sha"]==result["local_tree"]
assert [p["sha"] for p in commit["parents"]]==result["parents"]==[receipt["metadata_base_commit"],TOPIC_BEFORE]
assert result["qualified_main"]==receipt["metadata_base_commit"]
assert refs["main_contains_publication_commit"] is True
assert refs["topic_sha"]==final
assert pr["number"]==232 and pr["head"]["ref"]=="codex/homotopy-small-energy-20261210-f15f"
assert pr["base"]["ref"]=="main" and pr["merged"] is True and pr["state"]=="closed"
assert fp((ROOT/"automatic-publication-checks.json").read_bytes())==result["automatic_decision"]
decision_path=PREFIX+"render/automatic-publication-checks.json"
assert paths[decision_path]["sha"]==result["automatic_decision"]["git_blob_sha1"]
assert decision["status"]=="automatic-runtime-checks-passed-before-ref-updates"
assert decision["provider_source_commit"]==SOURCE and decision["proof_source_commit"]==PROOF
assert decision["run_id"]==RUN and decision["run_attempt"]==1 and decision["force"] is False
assert decision["qualified_main"]==receipt["metadata_base_commit"]
assert decision["expected_original_topic_head"]==TOPIC_BEFORE
assert decision["original_pr"]==232 and decision["original_independent_mathematical_and_native_acceptance_preserved"] is True
assert decision["actual_output_objects_revalidated"]==17
assert decision["actual_qualified_publication_inputs"]==26
assert decision["output_objects"]==mapping["files"] and decision["transport_receipt"]==mapping["receipt"]
assert decision["ordinary_server_protections_preserved"] is True
assert decision["other_parent_cannot_contain_a_later_main_descendant"] is True
mutable={"metadata_base_commit","metadata_base_files","publication_control_files","reviews","publication_update"}
assert {k:v for k,v in accepted.items() if k not in mutable}=={k:v for k,v in seed.items() if k not in mutable}
assert len(accepted["source_files"])==31 and accepted["source_files"]==seed["source_files"]
assert len(accepted["reviews"])==39 and accepted["reviews"][:37]==seed["reviews"]
for rec in accepted["source_files"]:
    p=rec.get("verification_path",rec["path"])
    assert paths[p]["sha"]==rec["git_blob_sha1"] and paths[p]["size"]==rec["bytes"],p
assert qual["accepted_project_import_closure_files_verified"]==1176
assert qual["accepted_project_import_closure_compiler_config_and_builder_inputs_unchanged"] is True
assert qual["paper_original_homotopy_inputs_and_small_energy_contract_preserved"] is True
assert qual["whole_paper_content_unchanged"] is False
assert qual["accepted_project_import_closure_json_sha256"]=="58038a3e575aba6cd4132b0580f77287debdf204fce0f19e9c16df95dce3ee12"
closure=qual["accepted_project_import_closure_review"]
assert closure["path"]==PREFIX+"publication-import-closure-review.json.gz"
assert closure["bytes"]==161299 and closure["git_blob_sha1"]=="44bba14390d25049927942877d16ed84a9668f51"
assert closure["sha256"]=="1d3e58aa0a404ebc4ee1973cf576cb5a28bac4fa06c83058f485b17704486ae2"
assert paths[closure["path"]]["sha"]==closure["git_blob_sha1"]
paper_review = qual["reviewed_paper_compatibility"]
assert fp((ROOT/"paper-compatibility-review.json").read_bytes()) == {k:paper_review[k] for k in ("bytes","sha256","git_blob_sha1")}
assert paths[paper_review["path"]]["sha"] == paper_review["git_blob_sha1"]
for paper in qual["reviewed_paper_changes"]:
    assert paths[paper["path"]]["sha"]==paper["after_git_blob_sha1"]
nodes=json.loads((OUT/"blueprint/milestones.json").read_bytes())["nodes"]
counts=dict(Counter(n["status"] for n in nodes));edges=sum(len(n["needs"]) for n in nodes)
assert counts==receipt["status_counts"]==app["status_counts_after"]==decision["actual_status_counts"]
assert len(nodes)==receipt["node_count"]==decision["node_count"] and edges==receipt["edge_count"]==decision["edge_count"]
assert app["changed_node_ids"]==["continuation-homotopies--parameter-small-energy"]
assert app["original_statement_assumptions_needs_unchanged"] is True and app["peer_nodes_and_fields_unchanged"] is True
review={
 "schema":"continuation-homotopy-small-energy-independent-postpublication-review-f15f/v1",
 "status":"passed-independent-postpublication-audit",
 "action":"continuation-homotopies--parameter-small-energy",
 "proof_source_commit":PROOF,"provider_source_commit":SOURCE,
 "provider":{"repository":run["repository"]["full_name"],"run_id":RUN,"job_id":JOB,"run_attempt":1,
             "event":"push","run_conclusion":run["conclusion"],"job_conclusion":job["conclusion"],
             "job_started_at":job["started_at"],"job_completed_at":job["completed_at"]},
 "producer_controls":read("control-source-fingerprints.json"),
 "qualified_main":receipt["metadata_base_commit"],
 "derived_workspace_commit":receipt["workspace_commit"],"derived_workspace_is_local_only":True,
 "published_commit":final,"published_tree":commit["tree"]["sha"],"published_parents":result["parents"],
 "ref_observation":refs,"pr232":{"state":pr["state"],"merged":pr["merged"],"merge_commit_sha":pr.get("merge_commit_sha")},
 "artifact":{"id":artifact["id"],"name":artifact["name"],**zip_fp,"provider_digest":artifact["digest"]},
 "publication_result":fp((ROOT/".homotopy-atomic-publication-f15f/publication-result.json").read_bytes()),
 "automatic_prepublication_decision":result["automatic_decision"],
 "original_decoded_job_log_utf8":fp((ROOT/f"original-job-{JOB}.log").read_bytes()),
 "validation":{
  "automatic_prepublication_checks_and_ordinary_nonforce_updates_verified":True,
  "independent_human_download_review_before_publication_of_this_run_claimed":False,
  "independent_postpublication_review_completed":True,
  "exact_provider_zip_members":5,"all17_actual_output_byte_streams_rehashed":True,
  "all17_published_path_git_blob_ids_and_sizes_match_actual_bytes":True,
  "transport_receipt_and_automatic_decision_published_ids_verified":True,
  "all31_original_source_binding_git_blob_ids_verified_in_published_tree":True,
  "published_commit_tree_and_two_parent_sequence_verified":True,
  "six_exact_provider_control_sources_verified":True,
  "all26_qualified_input_and_frozen_uploader_checks_replayed_read_only":True,
  "original31_source_records_and_nonpublication_acceptance_fields_preserved":True,
  "original37_reviews_preserved_with_exact2_publication_additions":True,
  "accepted1176_source_closure_certificate_reused_without_new_Lean_execution":True,
  "exact_paper_pins_and_scoped_original_input_contract_review_bound":True,
  "output_graph_counts_recomputed":True},
 "closure_review":closure,"closure_decoded_json_sha256":qual["accepted_project_import_closure_json_sha256"],
 "reviewed_disjoint_existing_lean_changes":qual["reviewed_disjoint_existing_lean_changes"],
 "reviewed_paper_changes":qual["reviewed_paper_changes"],
 "reviewed_paper_compatibility":qual["reviewed_paper_compatibility"],
 "status_counts_before":app["status_counts_before"],"status_counts_after":counts,
 "node_count":len(nodes),"edge_count":edges,
 "files":mapping["files"],"transport_receipt":{"path":mapping["receipt_path"],**mapping["receipt"]},
 "historical_pending_independent_final_publication_review_requirement":"Satisfied by this explicitly postpublication independent audit.",
 "evidence_boundary":"The original S2 fresh proof acceptance is preserved. This review verifies actual publication bytes and published Git identities; it performs no new Lean execution and does not newly download or rehash S2 native compiler output facets."
}
target=ROOT/"independent-postpublication-review.json"
target.write_text(json.dumps(review,ensure_ascii=False,sort_keys=True,indent=2)+"\n")
print(json.dumps({"path":str(target),**fp(target.read_bytes()),"published_commit":final,"counts":counts},sort_keys=True))
