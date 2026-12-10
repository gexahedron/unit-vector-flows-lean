{
  "schema": "b88d-native-parent-inverse-independent-source-review-v1",
  "verdict": "PASS_SOURCE_CONTRACT_AND_MATHEMATICAL_REVIEW_ONLY",
  "source_blob": "4e5474f1204a4c526b24e8809055307c9a277dd3",
  "intended_module": "JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeParentInverse",
  "public_head": "JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.eventually_inverse_strip_mem_domain",
  "public_theorem_count": 1,
  "active_parent24_batch_changed": false,
  "primary_sources": [
    {
      "blob": "0ff7aa0f5b92e4f0b31611eaa0a4ed4b25815993",
      "path": "JainFirst/Unconditional/ContinuationBubbles/FrozenPayloadChartShapes.lean",
      "use": "Exact NativePhysicalChartShape edge, domain_eq, literalEdge and signedEdge fields."
    },
    {
      "blob": "2f614a9ad77744f3580a4eebbd6e46154f0a3e76",
      "path": "JainFirst/Unconditional/ContinuationBubbles/PhysicalForestEdges.lean",
      "use": "NativeLiteralEdge is eventual equality of the physical imaginary coordinate with1 on the upper edge and0 on the lower."
    },
    {
      "blob": "7c3ca1b5ea4e2b4f48feb8d329732389c00379d6",
      "path": "JainFirst/Unconditional/ContinuationBubbles/CompactBubbleRootPacking.lean",
      "use": "compactRootDomain none=univ; compactRootDomain(some top)=boundaryHalfPlane for either sign."
    },
    {
      "blob": "f765bd8a5569b713b3801be9d154c11fc37ac001",
      "path": "JainFirst/StableExtraction3PlaneRescaling.lean",
      "use": "The exposed planeRescale is exactly c+r•q in JainFirst.StableExtraction."
    },
    {
      "repository": "leanprover-community/mathlib4",
      "revision": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
      "blob": "6e409fb317ecec19dd209fe684d4e294e0fe797a",
      "path": "Mathlib/Algebra/GroupWithZero/Defs.lean",
      "use": "Exact lemma mul_div_cancel_left₀(b){a}(ha:a≠0):a*b/a=b verifies the hRecover cancellation arguments."
    }
  ],
  "checks": {
    "quantifiers": "One eventual stage, then every physical strip point z. The stage depends only on eventual nonzero scale, literal edge and signed edge; no choice of z enters the filter intersection.",
    "plane_branch": "If shape.edge=none, domain_eq gives S=univ. The conclusion then holds for every stage and every z, without needing an analytic clearance argument.",
    "boundary_domain": "If shape.edge=some top, domain_eq gives the same literal boundaryHalfPlane. The proof intersects hNonzero, literalEdge top and signedEdge top on the original n clock.",
    "inverse_algebra": "With q=(z-c n)/(r n:Complex), exact_mod_cast gives the nonzero complex denominator. Unfolding exposed planeRescale and Complex.real_smul gives c+r*((z-c)/r). Reversing mul_div_assoc and applying the primary mul_div_cancel_left₀ cancel the left scalar. ring closes c+(z-c)=z. No sign or absolute-value replacement is hidden here.",
    "imaginary_identity": "Taking imaginary parts of hRecover yields z.im=c.im+r*q.im with exactly the signed real scalar. The physical-strip membership yields0≤z.im≤1.",
    "lower_edge": "For top=false, literalEdge gives c.im=0 and signedEdge gives0<r. If q.im<0, r*q.im<0; the imaginary identity contradicts0≤z.im. Thus0≤q.im.",
    "upper_edge": "For top=true, literalEdge gives c.im=1 and signedEdge givesr<0. If q.im<0 thenr*q.im>0; the identity forcesz.im>1, contradictingz.im≤1. Thus0≤q.im.",
    "actual_data_preserved": "The same c,r,S,n and z are used throughout. There is no new subsequence, replacement chart, center displacement, orientation flip or domain approximation.",
    "hypotheses": "Only actual chart-shape fields and eventual nonzero scale are used. No compact target, symplectic form, PDE, energy, convergence, no-bubble or class-conservation hypothesis is introduced.",
    "source_posture": "One public theorem, no new axiom or sorry/admit, explicit Std3 #guard_msgs. The source is an isolated text draft and is outside the frozen parent24 manifest."
  },
  "limitations": [
    "This review reads exact source contracts and primary algebra/geometry definitions; it does not claim Lean elaboration, warning cleanliness or fresh compiled acceptance for this draft.",
    "The statement supplies membership in the native parent domain only. It does not assert compact containment, eventual interior membership, convergence or a cutting/sewing theorem.",
    "The current parent24 run483a7aae remains unchanged."
  ]
}
