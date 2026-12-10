{
  "schema": "jain-440d-equation-receiver-pin-independent-review/v1",
  "result": "PASS for expected pins and independently observed source/controller/provider joins; archive receipt acceptance pending",
  "reviewer": "evidence_transport",
  "pins": {
    "bytes": 10042,
    "sha256": "c7a7d6867063c95d942e282372aedaa91d0dfe529219fd073fb8a906ec070eab",
    "git_blob": "03e2e477ba41afd57b6c0c198a4b8af265c1f043"
  },
  "checks": {
    "pins_exact_git": true,
    "preset_schema": true,
    "repository": true,
    "actual_plan_all57_source_bytes": true,
    "reviewed_source_map_all57": true,
    "exact_root_set": true,
    "actual_plan_checkout": true,
    "integration_tree": true,
    "head_tree": true,
    "integration_parents": true,
    "owned_source_commit": true,
    "reviewed_controller_bytes": true,
    "expected_workflow_predicate": true,
    "identity_equal_reviewed_CI": true,
    "expected_identity_digest_matches_printed_ABI": true,
    "printed_compiler_version": true,
    "original_run_metadata_hash": true,
    "original_artifact_metadata_hash": true,
    "provider_run": true,
    "provider_artifact": true,
    "actual_configuration_lake-manifest.json": true,
    "actual_configuration_lakefile.toml": true,
    "actual_configuration_lean-toolchain": true
  },
  "actual_completed_job_log": {
    "bytes": 1669589,
    "sha256": "3ed2846aa53de41de61b8beea2794eae7fe32c88550bc1c037f298dc6477ce73",
    "git_blob": "26260547873c9cadd16fc90297e8a8c446ba2db6"
  },
  "ordered_original_log_manifest": {
    "bytes": 5083,
    "sha256": "eb5c6a7a8e57a4da8aa3816d02ff29f783921ee2ca6509d247119e2333f2c829",
    "git_blob": "f03bd1eb404411394c94b0a56bd1e3f0d2ab2f3f"
  },
  "actual_controls": {
    "plan_source_commit": "15d33825f5bc5e0bd9eb54e00e987b8b989b98c7",
    "action": "continuation-maps--breaking-equation-continuity",
    "whole_project": false,
    "root_count": 57,
    "source_count": 57,
    "audits": [
      "JainFirst.Unconditional.ContinuationEquationContinuity.Audit"
    ],
    "comparison_base": "5248247e1a24878df4f141b0153b37a42d0ecb72",
    "plan_keys": [
      "schema",
      "action",
      "base",
      "comparison_base",
      "source_commit",
      "roots",
      "audits",
      "whole_project",
      "source_sha256",
      "changed_paths"
    ],
    "roots_equal_closed_preset": true,
    "sources_equal_root_set": true,
    "fresh_env": [
      "  FRESH: true"
    ],
    "strict_command_count": 57,
    "unique_modules": 57,
    "commands_equal_plan": true,
    "strict_run_prefixes": [
      "runs/1796889185403895887"
    ],
    "version_lines": [
      {
        "line": 629,
        "text": "2026-12-10T07:45:06.9418741Z leanprover/lean4:v4.36.0 installed - Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)"
      }
    ],
    "cache_abi_observed": [
      "46bc52e7df9951794fac271d46a5013a"
    ],
    "full_identity_json_printed": false,
    "workflow_sha_observed": false,
    "plan_original_lines": [
      778,
      970
    ]
  },
  "source_inputs_git": "8f47870f6ade6518df1b1848d4e51062403c8836",
  "provider_run_git": "1dd8a699261b89c012c4e5120dbab81613c9bfce",
  "provider_artifact_git": "0088b7c1be07b2ab844a406f602f182284de1861",
  "source_head": "becda8b43795144d699175f50d55b5b11a4e3ca2",
  "actual_integration": "15d33825f5bc5e0bd9eb54e00e987b8b989b98c7",
  "tree": "103b559c4324d2de5abebc4b2b2d3edbdb74717d",
  "reviewed_controller": {
    "bytes": 9125,
    "sha256": "1542a6e5d6c66604f68164a226d06d3a0d37bf5fd19b044fd85ef8c7edf7f27d",
    "git_blob": "9ae847d0cc08a1533d60d6142f45d3f0e6aecfac"
  },
  "identity": {
    "expected_matches_reviewed_CI": true,
    "expected_canonical_ABI_matches_printed_ABI": true,
    "printed_abi": "46bc52e7df9951794fac271d46a5013a",
    "actual_configuration_hashes_match": true,
    "full_original_checkpoint_identity_verification": "pending"
  },
  "workflow_sha": {
    "expected": "15d33825f5bc5e0bd9eb54e00e987b8b989b98c7",
    "actually_observed": false,
    "strict_check": "Authenticated original checkpoint producer field must equal this exact reviewed controller predicate before final output"
  },
  "scope": {
    "expected_roots": 57,
    "actual_printed_plan_roots": 57,
    "actual_printed_source_hashes": 57,
    "source_map_equal_for_all57": true,
    "distinct_strict_commands": 57,
    "FRESH": true,
    "whole_project": false
  },
  "no_receiver_or_gate_change": true,
  "no_archive_download": true,
  "no_acceptance_claim": true
}
