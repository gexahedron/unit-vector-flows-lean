# Forest ba0e: exact signed-square and polygon-inclusion compiler repairs

Status: source-only repair. No new executable acceptance is claimed.

## Bound execution

Repository: gexahedron/unit-vector-flows-lean.
Executed head: ba0e19ffb539dfad4abb4307d83c0ef9e495b6d6.
Run/job: 48683158709 / 149638994659.
Complete primary packet: 74151975da966800e7d3f83f18c79c8054e48cbb.
Full raw SHA256: fff02ea6c0b80efaa9f119ea0a83b916357d269b946ee8e7d88e89ae8066e58d.
The two owned blocks are the complete SignedSquareEndCorrection and PolygonClassInclusionCriterion diagnostics, including their dependent axiom-print cascades.

## Exact source bindings

- JainFirst/Unconditional/ContinuationLevelClass/SignedSquareEndCorrection.lean
  - Original blob: e69eaf60b52d43256df98832ea1f2f61350f1ce2
  - Original SHA256: eeda97f3324577f9dc994c889e69b84194d1bb045a4a9f99531eeb68486c2fcf
  - Replacement blob: 8054680ac3ccc76def148b1f6d0243188b4384af
  - Replacement SHA256: cf9fed0b25e422801acb1c908acd77558aa1188538e93341b3dba6409387b7ee
- JainFirst/Unconditional/ContinuationLevelClass/PolygonClassInclusionCriterion.lean
  - Original blob: 7cccea5d7363789a8912e5fbb047a1447190c98e
  - Original SHA256: 4192a678c61efd0a482b52424dfdf520e816af5d956cd260fe8e9f9f28331c26
  - Replacement blob: 7338fc339e3a98151fd41d97d1306f8601a0f595
  - Replacement SHA256: aac6ca8618db9a4cdefc251a49ec0616fb6b26b7fa068d105238b29d60f3d3dd

## SignedSquareEndCorrection

The sole primary error was the final simplification at original line 130. The transported cube equality still displayed:
- labels false / labels true rather than a / b;
- the continuous map projection of TopCat.ofHom H.toContinuousMap rather than H.toContinuousMap itself.

The repair adds the explicit definitional equality
  hMap : (TopCat.ofHom H.toContinuousMap).hom = H.toContinuousMap := rfl
and adds hMap and labels to the existing final simp-only list. The unchanged h0/h1 continuous-map equalities then identify the two actual homotopy endpoints. The end faces and their right-minus-left signs remain unchanged.

Only that final proof block changes. In particular, the public squareHomotopyEnd definition body is byte-identical to the executed e69 source, so this repair introduces no new material-body delta. Both theorem statements and all axiom-print guards are unchanged.

## PolygonClassInclusionCriterion

The three primaries were:
- line 84: next 1 was not definitionally 0;
- line 105: the short complex's tau3 component retained next 2;
- line 108: typeclass inference did not identify the short-complex homology monomorphism with the already established HomologicalComplex homology monomorphism.

The repair explicitly proves the two next-index identities with ComplexShape.next_eq' and the actual downward relations (0+1=1 and 1+1=2). It presents the tau3 target as f.f(next 2) before rewriting. Finally it constructs the exact short-complex homology Mono from the existing hHomologyMono and passes this and the existing hBoundaryMono explicitly to the unchanged opcycles-injectivity lemma.

Pinned primary APIs were fetched and read at mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:
- Mathlib/Algebra/Homology/ComplexShape.lean, blob 30ac24f6bb3bc5886e7aaa2f86e8f2b78670c8a8: next is a choice, next_eq' identifies it from an actual relation, and down uses j+1=i.
- Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean, blob ea15957f26a785353eea7dc8b23652fb74d39891: shortComplexFunctor is the prev/current/next short complex; its tau3 is f.f(next i); HomologicalComplex.homologyMap and opcyclesMap are the corresponding ShortComplex maps.

No new homology, boundary-zero, class-injectivity, label or end-data assumption is added.

## Mechanical scope checks

For each module, reversing only the listed local proof-block replacements yields the entire original file byte-for-byte. Both original source SHA256 values were recomputed and match the complete diagnostic packet. Imports, public declaration kinds and propositions, all guards, private algebraic helper contracts and all material definition bodies are unchanged.

No branch, source inventory, audit, manifest or proof control was modified. The failed run's generated sorryAx cascades remain failed elaboration evidence only. Standard strict recompilation and the exhaustive fresh type/body/axiom audit are still required.
