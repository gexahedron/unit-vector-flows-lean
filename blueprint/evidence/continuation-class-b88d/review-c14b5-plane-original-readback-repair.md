# Independent review: literal original plane-probe index readback

Source: JainFirst/Unconditional/ContinuationLevelClass/OriginalPackedPlaneProbeLimit.lean.
Executed blob511043ee8bcdc6ca5113fd7edbb8a755683f91ff.
Corrected blob e0a67c0e3db7f598866a484e8dbd3324b7cdbfde.

I independently fetched both complete files and the exact terminal c14b diagnostic packet1175c33e24dbd0ca8ebf46e0391a39e07c17dac1, run48645043693/job149504702842, sourcec14b5cb88e66a8e716a5aa59026f47dcf411003c. The primary line288 error reports hValue at P'.subsequence(τ n) while the goal is the preimage membership for P.subsequence(sel(τ n)). The sorryAx guard entry is a consequence of that failed elaboration.

The entire file delta is exactly the three-line replacement of the final simpa:
- explicitly change preimage membership to the same original value lying in U;
- prove the literal identity P'.subsequence(τ n)=P.subsequence(sel(τ n)) by rfl;
- include that identity in the existing source-coordinate simpa.

P' is the original P.refineOriginal sel hSel. Thus the new equality reads back that actual refinement and does not replace a source clock, map, packet, radius, mark or witness. The earlier hSource remains the same exact physical affine recovery. All public propositions and guard blocks are byte-identical; no analytic premise or conclusion changes. No linter or axiom check is disabled.

Result: the correction passes independent source/contract review and directly addresses the complete reported mismatch. Strict compilation and fresh audit are still required.
