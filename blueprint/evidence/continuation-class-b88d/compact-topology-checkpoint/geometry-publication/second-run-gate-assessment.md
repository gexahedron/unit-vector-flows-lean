# Independent assessment: geometry publication and a second shared CI run

The second shared PR run was an additional gate in our authored checklist and PR prose. I found no such separate same-input requirement in the actual repository instructions. **This does not presently approve the merge against latest main**, because main's Lean inputs have since changed.

## Required checks and live settings

AGENTS.md a8036760936e5fe6947bde3efeb742a02bde4b90 requires fresh owned-root checks, exhaustive axiom audits and independent original-contract/evidence review. Those gates were completed for geometry fe599 and are bound by acceptance 743a3fc65392d298d9bbc7a1402b4d6915989f2c. Current docs/build-cache.md ca7bd6b9060de9c419fdb75442a04227f7c10b06 says existing branch-specific validation recipes remain valid and distinguishes cache progress from proof acceptance. ci/lean/README.md 0ca2bfe35212d4e304a6d1e9c82843fc6f1e9afc imposes manifest and changed-source scope requirements. Neither adds a mandatory second run over identical accepted inputs.

The extra wording appears explicitly in our checklist 6a15182e32d032840fa633a0dac45a2f07d7a513 and the current PR #297 description. If the plan changes, correct that prose transparently rather than claiming that this integration run passed.

Live branch metadata reports classical protection disabled and required-status enforcement off with empty contexts/checks. The sole listed active ruleset, 29166462, contains only deletion and non-fast-forward prohibitions, with no bypass actors. The detailed classical-protection endpoint returned 403, so I do not claim privileged access to every administrative setting. Any real server-enforced condition must remain respected; use an ordinary, non-forced merge only.

## Exact carry-forward limit

Publication 7c85589ead69753ee7f677a7316b743879de2173 retains the accepted fe599 entire JainFirst and ci subtrees, umbrella, toolchain and Lake pins. Direct file reads also confirm unchanged ci.py e54aab6a61d786c96d0ea94301f92240e4296ae5 and lean_gate.py 6ca3bf0ddf9629f721a4c1c494534d33da641d4b.

The newly observed main is 047f7b81a00ef0da1332f0d0ed19051c114a0a5c, tree 3ce4ce3c25db7e9f374244911329510d2d45f608. Its JainFirst and ci trees differ from the publication's ffb7 base. Pins, AGENTS, tools and .github remain exact. Thus the earlier complete-source-identity argument is insufficient for today's merge result. I did not perform a new dependency graph walk.

The running shared run48808233402 reports publication head7c855 and event baseffb7. Its actual checkout must be obtained from execution evidence before claiming that it covers later main changes.

## Recommendation

Accepted fe599 normal/fresh/audit/semantic evidence can suffice for an ordinary merge **if the concrete merged candidate preserves those relevant inputs exactly**, or if the actual new changes are shown disjoint from its accepted dependency inputs using existing evidence. A changed relevant dependency requires applicable verification. Do not insist on a redundant second run merely because our checklist called it mandatory, but do not replace a current compatibility check with the old global equality.

Preserve current main's peer changes, leave any real merge/status restriction intact, and keep shared CI diagnostic only after the relevant input-identity question is resolved. The overall conservation action remains Open.

Detailed source-root/controller/settings binding: 7aa2d842ee4a133eaf1981628bbc4eb18ffb57f6. No merge, ref, workflow, status, fixture or proof-source change was performed.
