# OriginalCylindricalCommonRootJunction: root5c compiler repair

Status: source-only repair; new executable acceptance is pending.

## Exact execution and source binding

Repository: gexahedron/unit-vector-flows-lean.
Module: JainFirst/Unconditional/ContinuationLevelClass/OriginalCylindricalCommonRootJunction.lean.
Executed head: 5c37a1d084951f1257ca85855cd63dff390b9a1d.
Run/job: 48682755697 / 149637604997.
Complete primary diagnostic packet: 1e498509c7e2029d1740cbf2d6d52b723908691e.
Full raw SHA256: 70359cca3ee70fcb542f9df26ed4d6ae6148a18df66dade2da527e6b6d8844de.

Original source blob: 40ba0f88bf035bcae079a419de6b6af120a0adf6.
Original source SHA256: bb2b156cb4ce37c7e5647d4668c633ba91c1f2dbe1090c2b6aa2af3c592d70f9.
Replacement source blob: 8348681e7ead9f97e36212232e0b668ebb2a6266.
Replacement source SHA256: d20d9ab3ea1d0280e992c2a31c73dedd4075f76f35bbf657c9f99b4273c564ce.

## Bounded proof-only repair

The six primary diagnostics are at original lines 211/213, 228/230, and 245/247, one pair in each actual root branch (signed disc, interior sphere, boundary sphere).

1. At each of the three hOutside transports, the existing simp-only list additionally unfolds PhysicalAffinePacking.refineOriginal and Function.comp_apply. This exposes the same original center/scale at psi(nu(tau(n))) on both sides. The original full circle or signed full rectangle condition and all cut assumptions are retained.

2. Before each existing final simp with V.full_exact, an explicit change presents hh with the original subsequence P.packing.subsequence ((psi composed with nu) (tau n)) and endpoint V.full j.2.val. This is the definitional original clock and root-label readback of the already supplied refined packing and Qpsi. The existing V.full_exact then rewrites the exact saved site's filled value.

Direct primary read: CylindricalBubbleAllSiteRootWindow.lean, blob 613fbd355faf3a5c19d39d24219b0b41abb95b43, defines
  full_exact : full j.2.val = (A.roots j).filledValue
for the very same V returned by P.site_root_window j. Thus the repair uses no substitute level, puncture, constant, or root.

## Preservation checks

The entire replacement file was mechanically reversed by deleting exactly the three new change blocks and reverting exactly the three simp-list extensions. The result is byte-for-byte the complete original source. Both public theorem statements, their declared kinds, all imports, all guards, all actual producer calls, the strict initial/future selectors, every all-root nearest comparison and all full-cut hypotheses are unchanged.

The old source SHA256 was recomputed and agrees with the complete compiler packet. The only earlier provisional blob b0d449874474434b22e32d90fb00742258702e16 differs from the replacement by continuation-line formatting and is superseded.

No branch, inventory, audit, build control, or source assumption changed. The generated sorryAx guard cascades from the failed execution are not accepted evidence. A new standard strict build and exhaustive fresh audit remain required.
