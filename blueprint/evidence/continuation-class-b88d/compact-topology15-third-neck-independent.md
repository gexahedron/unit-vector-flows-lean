# Independent compact original neck repair review

Result: PASS for the bounded source repair. Compilation acceptance remains pending.

I independently read both full sources, the complete actual diagnostic packet12be4af0e5de72e1c3590d8801b70aa5aebee0a9, author receipt065f58d6e6d6e8d1be1da834375eb85d6b32c352 and machine4c5f8a30fec9e3c5e4c3d3d7aa203206ae2c7377. My independent machine record is7c9ee4025d7449ef391fa8ce119a31d47730cbe8.

- Path: JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalNeckReadback.lean.
- Before:107d46bc5e03bbb8be33b3759b1d90862a646898.
- After:4eea8663a68269b84902c0ed022ec93a9791d1e2.
- Actual source:cdd2c1a5e4fac25cbba7b12740566a7185c1bacd; run48856849130/job150236818559, attempt1.
- Raw SHA256:9c64d0357c6e25c08b9c571ffae43bd6d852bc7f27005da32622d627f37055a7.

The full owner block2555–2580 exhibits precisely two type mismatches: after the restricted simplifier, the false and true endpoint-ray sets retain Boolean conditionals, while the goal has Iic0 or Ici1. The candidate changes exactly the two source109/111 occurrences of `simpa only [compactForestSignedEnd]` to `simpa [compactForestSignedEnd]`. Whole-file forward reconstruction and inverse restoration are exact.

I read the endpoint theorem and its own two-case consumers in CompactEscapingLimits blob38de9164210cbfe4055d33684ba247ce3afe2a66, and the literal signed-end definition in CompactBubbleForestLevels blob4673b8327eb9bf78dd0f2eac5c831f5a085d143c. The input theorem is unchanged at false and true; the added ordinary simplification reduces those exact fixed Boolean branches. The already repaired MatchedLevelExistence ef01c90a601942119df64ef2a2ed84a718234e14 uses the same two simplifications and was actually Built in the same job at raw2554. That normal build is supporting evidence for the precise pattern, not fresh acceptance of this candidate.

Both complete public headers are identical at lines55 and121, with SHA256105a055730c38bda69f8758c3c22b40ad5ad6100425ec556f23e6b8f56b5e7e2 and a7bb2ed8c4e440634571d29311e649f194a13b6b80e16a2430ffea7c36ad786e. The exact source inverse proves preservation of all hypotheses and conclusions, original ordered packet and packing clock, full chord maps, imports/options/heartbeats and axiom-print strings. There are no private or material declarations in this owner.

Candidate SHA256 is bb7def5ef345526ffa0874bac18e2e677a625dfbc7f2f0fb254c2e76c3f8057c; length8,192 UTF-8 bytes/7,783 UTF-16 units/163physical lines. No source correction is requested. No new premise, selector, admitted proof, gate change, ref mutation or acceptance claim was introduced.
