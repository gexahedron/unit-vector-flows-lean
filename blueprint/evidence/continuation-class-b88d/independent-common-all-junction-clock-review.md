# Independent review: one actual clock for all four cylindrical junctions

Repository: gexahedron/unit-vector-flows-lean.
Reviewed source: JainFirst/Unconditional/ContinuationLevelClass/OriginalCylindricalCommonJunction.lean.
Exact blob: 32cb402fc560ace43df8f9ce8952cb7688434da2.
Public theorem: CylindricalBubbleAllSitePacking.exists_common_all_edge_junction_clock.
Status: independent mathematical and source-contract review passes; this isolated source has not yet been compiled in the frozen 15-origin scope.

## Inputs and output
The input is the actual all-site packing P, the original strip energy bound, its supplied matched original forest, and NativeForestNearestRows of that same forest. No per-edge junction limit, clean-mass conclusion, auxiliary image-smallness, or independently selected readout is supplied.
One strict sel is returned before all choices of original child, parent, attachment q, further strict tau, probe and growing radius. The values in the conclusion are exactly the original strip at P.packing.subsequence(sel(tau n)); the target is exactly P.packing.map parent q. The geometric premises are the actual parent-coordinate limit, eventual original closed-strip membership, the full original child cut exterior, the slow cut/parent scale ratio, and nearest comparisons against EVERY direct child at that same recorded parent and q.

## Exact four-way dispatch
I read the complete 279-line source and the actual native_physical_attachment_cases producer in PhysicalForestEdgeDispatch (blob e90f78ab945ffa4743edab04af6ac6a437adadbc). Its four alternatives match the four calls, in order:
1. plane child / plane parent -> OriginalCylindricalPlaneJunction 36795409e18b028df1a5f72b576f5b98842d4683;
2. same-edge boundary child / disc parent, q.im=0 -> OriginalDiscParentBoundaryJunction 60ea928cdf4633c933bddbd717a220173784c7b8;
3. plane child / disc parent, q.im>0 -> OriginalDiscParentInteriorJunction 6a39a509fdd9445778a8a329c7a1c2fa72ab16da;
4. plane child / disc parent, q.im=0 -> OriginalDiscParentZeroJunction a4e313781a9f62e228bdf83d5ced5f240725484c.

For each alternative I checked the complete called theorem signature. Shape equality simplifies precisely the match in hOutside. The boundary branch receives the slow-ratio and strip premises; the zero-height branch receives the original strip premise; the plane and positive-height contracts need neither additional premise. No branch identifies an interior plane attachment with a boundary clearance attachment. The lower/upper rectangle expression retains the original child shape and absolute physical width, and includes the seam.

## Refinement and provenance
The finite mechanism is the already reviewed 81eeb31f1fe2993502f34e3225215b461045b836 mechanism extended by the two missing physical cases. It uses the actual site's geometry and its refineOriginal operation, P.payload/refineOriginal, P.retains/refineOriginal, P.actual/refineOriginal, and the same original maximality. Nearest-row refinement 386a062b29e2d20e9bc78718b1cc9c7fd28da581 preserves the literal parent function; hParents transports every competing sibling, not just selected disc children.
The selected edge's root determines site_geometry, and Jpsi supplies the original graph, compactness, confinement, actual branes, traces, gauges and closure data. Energy is pulled back on the exact P.subsequence composed with psi.
When a later call names parent' and q', Option.some injectivity identifies them with the same stored pair; it does not choose another attachment.

Good(child,sel) quantifies over every later strict tau. Hence hPreserve is direct composition nu o tau, and the existing simultaneous_strict_refinement induction (DescendantNeckFiniteRefinement blob 82a7d50a780d920b8d955e4a7eb6d708a4af656a) retains all earlier edge estimates while choosing the next one. This is sequential finite refinement, not an unjustified intersection of independently chosen subsequences. Nodes with no recorded parent satisfy Good vacuously. The final original strictness is P.packing.strict.comp hSel.

## Scope
This proves a source-level actual per-edge exterior-probe statement on one common original clock. Nearest-child selection, conversion to uniform exterior control, patched-cap restoration, and finite exact class surgery remain separate consumers. It neither prunes the original forest nor asserts a Floer equation for a patched complement. No claim is made here that the full class-conservation action is closed or that this new source has a successful Lean build.
