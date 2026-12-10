# Coherent12 final receiver pins: bounded independent review

## Conclusion

PASS for using pins blob 083474de3e56bae76da159899e86f8f32d039f34 as the expected predicates for the unchanged final-mode source-only receiver. This approves the pin/source/provider binding for reception. It does not claim the checkpoint has already been received or authenticated, and does not close the original coherent-family producer action.

The pins are 3399 UTF-8 bytes with SHA-256 15329db4db8eb5404f6308707dfd075b2a0f8c28a7fa23c6b33b25297d35a619. They select the exact closed coherent12 preset, including CoreAudit440d, with no added or omitted root.

## Actual source and provider bindings

I compared every source_sha256 entry with the actual twelve-root plan printed by completed producer run 48493913706/1, job 148971334902, whose full original log is preserved in manifest 34f48207dd3d85cead3b0993cecd69273f48aea2. All twelve entries match exactly, including audit source 4be1cbfde0204b80fde00ea302c44fd39edf2c9b / SHA-256 b5a0fcc747e743922ea940e52b8e9d84e3156fab45b4465137478d7153d6d0c6. The actual log confirms FRESH:true, the twelve strict commands and the complete 11-origin/68-required-head CoreAudit execution; full row and compiled-contract review is packet 45fc4c3c32f82dcab49b4769f62cb813eba807bf.

The head and owned source are 38f9153fffc2ad1f5c39b376f2f6cd034ae5d32f. Actual checkout and integration are 03ae485ed750bd68927ae17e1cf109a87c8c631c. Reviewed validation and integration trees both equal c86a663c166deb63e6ba751edafbd6ab427de995. The printed base/comparison base remains becda8b43795144d699175f50d55b5b11a4e3ca2.

The expected compiler/configuration identity equals the reviewed source-inputs identity in blob 949c2c1d8b84255ee9c2fb97e02343805b52f7fb. The checkpoint must still authenticate that exact identity; this review does not present the expected compiler hash or configuration hashes as newly observed checkpoint facts.

The complete original run JSON is blob 1d23d21e1631c5735bcd2017bfb172feaf1a069f. Its original UTF-8 SHA-256 ba734d86893c4fd13bedc8e9692a217927ab037c8f6c4ddae142964e4b68e7c9 equals run_metadata_sha256.

Selected artifact JSON 8ddee3b6ce230df002ffbcc48a944e88e26fe531 is exactly JSON.stringify(the sole original artifact object, null, 2) plus LF, using the full object from original collection blob 8c6b5da10d8c594688f42c903803b6f66fb5e4d6. No field was omitted, changed or inferred. Its 838-byte body has the pinned SHA-256 7ff6e1111337a2989d146e251cd8f66f0171575c6570cc33f1e36bb51deca3dc. The preserved original collection remains available in provider packet 560cf742bde1a4d6652ccafa5aaad2e56955a0e7.

Artifact ID 16380272966, name lean-checkpoint-1, source run/head, completed successful provider status, 3,679,461,614 outer bytes and SHA-256 56a3299e26e11a7f8f5ecfae94d96f223d266cf5a44d395e3bccb4661d1585c2 all match the original provider records and job-log upload finalization.

## Expected workflow SHA and authenticated observation

The value workflow_sha=03ae485ed750bd68927ae17e1cf109a87c8c631c is explicitly a reviewer-selected expected controller predicate. The standard source-only job log does not print a native-style workflow identity marker, and this review does not fabricate one.

I checked the unchanged receiver at 4558461c149b15609297e9144af930476c33e9e0. validate_pins constructs an expected producer dictionary containing the expected repository, run, attempt, event, integration SHA and GITHUB_WORKFLOW_SHA. During authenticated checkpoint streaming, the receiver requires marker.producer to equal that dictionary exactly, together with the exact marker.identity and marker.source_commit. The pinned common producer controller e54aab6a61d786c96d0ea94301f92240e4296ae5 writes these six producer fields directly from its environment into checkpoint.json. A missing or different checkpoint workflow value therefore fails the existing check; it is not replaced, normalized or accepted by this pin review.

Successful final output is published only after full outer/inner/inventory verification, these producer checks, complete original reports and output binding, and the atomic no-replace commit. Thus selecting the expected workflow predicate before reception is compatible with the unchanged strict check. The actual checkpoint observation remains pending.

## Unchanged reception controls

The receiver source was rehashed as 39,833 bytes / SHA-256 7971f3741dd2a537f6f1d7f30a14baaba00fad812227c1acbf60bf000d9bbb95. Its closed preset requires exactly the twelve roots and singleton CoreAudit440d. Final mode requires all twelve passing original compiler records, stable inherited inputs, the complete twelve logs and seventy-two facets, their original inventory hashes and matching source/compiler identities.

Helper 10d4ffde45ffb7173161cfac04ecf8aba22aed97 was rehashed as 18,348 bytes / SHA-256 414560ee6693091e0a02329e7ad11e88c8fc6d5c8e3352ab2b588405349a16dc. It invokes this receiver with mode=final and checks the exact complete root/log/facet counts before preparing transport.

Template ade1b83438eb16b0494481e5a6749bd66181343a was rehashed as 5,048 bytes / SHA-256 0a8ad76705120f5370afba7816d0d0e27884c6e0fd42441211bfe6830aac4cd0. It retains the same-repository owned-branch guard, read-only contents/actions permissions, reviewed source-hash checks and run/attempt-specific handoff. Separate equation57 and coherent12 consumer heads/runs must retain their own actual consumer identity and payload; no attempt or scope mixing is authorized by this review.

No receiver/helper/template change, test rerun, artifact download, original metadata replacement, ref mutation or blueprint status change was performed in this bounded review. Original-receipt/import/output authentication and the already identified CoreAudit-log double-hash join remain reception work. The full coherent producer action remains Open.
