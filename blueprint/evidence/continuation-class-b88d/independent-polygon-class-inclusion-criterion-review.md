# Independent review: polygon-class inclusion criterion

Reviewed source: `JainFirst/Unconditional/ContinuationLevelClass/PolygonClassInclusionCriterion.lean`, Git blob `82840572b20b4e3fc6427e309dbbb3447e089a43`.

Status: mathematical and exact-source contract review passes. Compilation and an exhaustive fresh axiom/origin audit remain pending. This receipt does not certify the entire continuation level-class action.

## Actual public contract

The public theorem `JainFirst.PolygonClass.inclusion_map_injective_of_labelled_chain_quasiIso` concerns the literal map induced by identity on the ambient space and inclusions of the actual labelled subsets. Its two inputs are a quasi-isomorphism of that same labelled-chain map and monomorphism of its degree-zero component. Its conclusion is injectivity of the actual integral `PolygonClass.map`. It does not require a zero end boundary, replace classes by area/Maslov scalars, or introduce a different ambient map.

Both inputs remain genuine obligations for a concrete label inclusion. The source expressly does not infer them for arbitrary enlarged supports.

## Checked argument

The private short-complex lemma proves that injectivity on homology together with injectivity at the target of the differential gives injectivity on chains modulo incoming boundaries. If an opcycle maps to zero, naturality and the monomorphism on the third short-complex object force its outgoing differential to vanish. It therefore lifts to homology. Naturality of the homology inclusion and monomorphism of the homology map kill this lift, hence kill the original opcycle.

This is the required extra step beyond homology invariance: arbitrary polygon classes can have nonzero outgoing end data. The proof does not silently identify opcycles with homology.

For the actual mapping cone, the ambient chain map is the identity. The supplied labelled-chain quasi-isomorphism and ambient identity give a cone quasi-isomorphism. The supplied labelled degree-zero monomorphism and ambient degree-one identity give a cone degree-one monomorphism. Thus degree-two cone homology is injective and the third object of its degree-two short complex is injective. The private lemma applies to degree-two opcycles, precisely the existing polygon-class definition.

## Primary source bindings

The review read these exact sources, using the existing project pins:

* Project `JainFirst/Floer/Cards/PolygonMapCore.lean`, blob `b24d2a28e22c9a354cccfceef9a2d8463409dd1e`: `labelRestriction` is the actual subtype inclusion; `labelledMap` is the coproduct map; `mapComplex` is the mapping-cone arrow map; `map` is its degree-two `opcyclesMap`.
* TauCeti revision `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, `TauCeti/Algebra/Homology/HomotopyCofiber.lean`, blob `b417ed72a2c91100d828483e6525f0d74378c787`: the actual signatures of `quasiIso_mapArrowHom` and `mono_mapArrowHom_f` give the stated cone conclusions. For the down-shaped chain complex in degree one, the source summand is degree zero.
* Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Homology/ShortComplex/Homology.lean`, blob `048e23904f8b52cabff53855ace082789896e88d`: the directions of `homologyι_naturality` and `liftHomology_ι` match the proof; the existing `isIso_homologyMap_of_isIso_opcyclesMap_of_mono` proof uses the same reverse `fromOpcycles_naturality` cancellation.
* The same Mathlib revision, `Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean`, blob `ea15957f26a785353eea7dc8b23652fb74d39891`: `HomologicalComplex.opcyclesMap` is definitionally the induced map of the corresponding short complex.

No source change is requested by this review. The forthcoming literal graph-label retraction must provide the actual labelled-chain hypotheses, and any final application must keep the original full end paths.
