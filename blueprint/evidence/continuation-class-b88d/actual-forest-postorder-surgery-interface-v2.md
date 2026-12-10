# Minimal invariant for finite surgery on the actual original forest

Repository: gexahedron/unit-vector-flows-lean.
This is a bounded implementation design from read source contracts, not an asserted construction of the finite surgery. This revision corrects the child-only exterior shortcut in the previous report cce39006db1c71d402ece38f1fae6c6fdbee0caf.
The new continuous-node adapter is NativeContinuousNodeExcision.lean bb687a5d2b8e74a7da22b783e3033c5fb40a83f2 (three heads; independently reviewed94938060548c95e1512b91684d04c19d8e9b433b plus header addendum94399d9d07701357a910ec4aa34e29f0a19d8e97; compilation pending).

## 1. Keep the original forest and all class operands
Use one fixed original P and T, with a strict current clock sigma. Never replace the original parent function, delete children, or apply original maximality to a surgically modified square. A finite set Done is closed under original descendants. Its frontier consists of processed nodes whose recorded parent has not been processed (including processed original roots). Distinct frontier nodes are incomparable under the original upward parent path.

The global complement is w_n : C(Square,M), with its actual fixed lower/upper labels and both full end paths. The class invariant is
  class(original selected square) = class(w_n) + sum_{i in Done} T.fixedPairNodeClass i.
Every summand is the same original frozen node operand; none is computed from a new sphere or disc representative. Boundary nodes retain the positive complex orientation already encoded by the accepted upper/lower class transfers.

## 2. Analytic/geometric invariant needed by the next step
In addition to labels, full ends and the class equation, retain:
* A full circle or literal signed lower/upper rectangle for each frontier node, not only a puncture-trimmed test set. Include its seam.
* Outside the union of frontier cuts, w_n differs from the original physical map by an error epsilon_n tending to0.
* Inside each frontier cut, w_n lies within epsilon_n of that original node's attachmentValue.
* Every direct-child cut's physical width divided by its original parent scale tends to0, with the original relative-center limit. For each original path-incomparable chart, retain radius * max(abs original scales) / distance(original centres) tending to0. This stronger distant-chart schedule is needed because compact parent tests must avoid incomparable frontier cuts too. The matching equation in T.forest.parent_match identifies a direct child's cap value with the literal parent map at its recorded attachment.
* Original affine convergence of w_n on compact subsets away from the unchanged parent attachment set.

Do not strengthen the existing disc surgery to exact equality outside its rectangle: its published output is a global seam perturbation smaller than a chosen kappa and exterior closeness of the complement. That quantitative error is enough. A new disc step adds at most kappa to the old exterior/cap budget; the spherical step has exact exterior equality.

## 3. Geometry for a frontier, including former internal nodes
OriginalForestAntichainFootprintSeparation.lean9210f03b08baa0ae31e3a31013da58ff6da29c42 proves path-incomparable nodes distant and gives a common eventual tail of pairwise disjoint fixed bounded physical footprints. It uses actual nearest rows and the original P.pair alternatives, with retained upward paths; it has no separation hypothesis and does not require the nodes to have been original graph leaves.
For a fixed accuracy/radius profile, use its disjointness conclusion as part of the eventual certificate. The theorem itself concerns fixed bounded tests, so growing-radius disjointness must be obtained by the common slow diagonal rather than inferred directly.

If an unprocessed parent is ready (all its actual direct children are Done), the frontier nodes below it are precisely those direct children. Every other frontier node is path-incomparable with this parent. The finitely many child cuts can eventually be contained in the next parent cut by taking Rmin beyond all finite child attachment coordinates and using their relative widths tending to0. Boundary containment must use the actual full-rectangle enclosing-radius bound, including any seam perturbation support that the implementation elects to retain.

## 4. Restoration followed by an actual continuous-node cut
The accepted child-only approximate-parent readback aa3b09d49932e62ce0512687f7dd80d1e4a9f973 cannot be applied directly to a general finite frontier: its global exterior comparison is outside only the direct-child cuts, whereas the real complement also changes at incomparable frontier cuts.

The new isolated OriginalFrontierParentReadback.lean8c06930c7008c54765d0441697584b3f7529b93a supplies the needed replacement. Its exterior estimate is only outside ALL frontier cuts. It retains the original P/T, arbitrary moving original tracks, and supplied strict clock. Actual parent_site and relative child widths make compact good parent tests avoid direct-child supports. Original path incomparability,9210's distant-chart limit, and the stronger weighted schedule make the same tests avoid every incomparable support. One finite eventual intersection then gives uniform compact readback and TLU off the unchanged original attachments. Its independent source review is d00abd5faf1219a51b890e47596afbd20a0b78b3; compilation is pending. The structural frontier classification and selected radius estimates must come from the actual finite construction, not be inferred for an arbitrary set.

Root's PatchedParentJunctionRestoration016c02c16bc4aaade0770e24a00db072ecdc91d7 then converts actual original exterior-probe limits plus shrinking cap neighborhoods and cap errors into whole-parent TLU through the existing OriginalWholeMarkConvergence consumer. No differential equation on w is used. Physical radius R in the readback input must include the actual enclosing factor for each full rectangle or other support; a fixed enclosing factor is compatible with every stated vanishing rate.

For represented parent attachments, the reviewed common original all-child consumer e8b17837948a81a7a99e150aa18bd2cad4fbe134, and its parent-domain form f7d1c9644b31ac2cbaededb8097000b8eafacdcd, supply that original exterior-probe input on one common clock. Extra stored exceptions are not automatically represented children; use the accepted original no-atom/filling route for those points. Root-level-to-bubble junctions remain a separate original analytic producer, not a consequence of the parent-node theorem.

Once whole-parent TLU has actually been proved, bb687 provides the required next local surgery with arbitrary continuous w, the original chart sampled at sigma, actual shape/anchor data and literal original payload:
* lower: constant cap on the full lower rectangle, protected original core in its seam map, both full ends and opposite boundary unchanged, global seam error and exterior error bounded by kappa;
* upper: the analogous upper rectangle using the original negative signed scale, with no orientation reversal of the node class;
* sphere: exact physical equality on the entire full circular exterior and cap image within epsilon of the literal sphere mark.
Each conclusion removes precisely T.fixedPairNodeClass i. The new complement becomes the next w; the parent replaces its children in the frontier. This is a genuine single-node interface, not an assumption that an entire finite family of complements already exists.

## 5. Accuracy and clock bookkeeping
The continuous surgery APIs take fixed positive accuracy and fixed Rmin before their eventual tail. Apply them for a sequence of fixed accuracy profiles (for example 1/(k+1)), retaining every exact class, end-path, label, separation and containment certificate. The actual radii they return may be nonmonotone or arbitrarily large.

ActualForestSlowRadiusDiagonal e4133b662cfabf8a168e236d95b39e6bdef6870e provides a strict diagonal preserving arbitrary chosen certificates while slowing finitely many radius-weighted scale ratios. Its completely generic exists_strict_refinement_vanishing_weighted_scales is usable without assumptions on source boundary labels. Its existing forest convenience theorem is stated in the constant-original-label section, so for a moving original source either use the generic numeric theorem directly with the actual parent_site ratios or generalize that convenience binder faithfully; do not silently relabel P or assert that its specialized type already applies.

The new OriginalCutDiagonalAllCharts.lean a079246c50c5e80bd49be2811db2744e15b8855f applies the generic numeric result to the original node anchor, actual parent ratio, and the reciprocal distant-chart ratio for every original incomparable chart. It keeps all chosen certificates and produces absolute physical shrinkage, parent-relative shrinkage, and the distant-chart control needed by8c069. It already permits arbitrary original moving tracks. Independent source review427a6ae2792b573dc3a61cd9f6602a03bf91d308 also verifies the header-only moving-track generalization of ActualParentCutShrinking.lean4df86ca81bf0fed74d2bb00b1572cd5c8506e811. Both remain compilation-pending drafts.

Because the original junction estimates quantify over every later strict refinement, all finite-stage refinements preserve them. Reindexing never changes the original node class, curve, parent label or root.

## 6. Final assembly remains real work
After the finite postorder construction and root-level restoration are established, ContinuousSquareClassSewing f81b58dd93fa17d9b742281d056753a86883d60e can sew the final continuous complement to the unchanged reference levels with exact full chords. It requires no Floer equation or confinement assumption on that complement; its final head obtains compact reference ranges from the finite continuous level squares.
Telescope the finite class identities only after all such complements and matching certificates have been constructed.

The local continuous adapter now allows arbitrary original moving source labels, but its Q/T frozen roots and w use one literal fixed pair lo,hi, exactly as fixedPairNodeClass requires. It does not invent the final moving-collar or frozen-to-fixed-pair transport. The full continuation class-conservation action is therefore not marked closed by this report or these isolated sources.
