# Owner repair receipt: forest algebra, first e125 diagnostics

Status: source repairs prepared; independent review and compiler rerun pending. No successful elaboration or fresh acceptance is claimed.

Repository gexahedron/unit-vector-flows-lean. Exact failed source e12597f392b5f4235799508cc89651f16f5b5a89, run48672293223/job149601224932. Complete primary diagnostic packet443a4a5c5b8f7be4ee5b8a642d4f0f65dc5c35de; raw SHA2563c91b4220037e5cb6e6e9a091262daba5af1c4f2c9863524417eb2074a8b6397. These were the two assigned owners only; no other module, branch or proof control was edited.

## Exact sources

```json
[
  {
    "name": "PolygonClassInclusionCriterion",
    "old": "82840572b20b4e3fc6427e309dbbb3447e089a43",
    "next": "7cccea5d7363789a8912e5fbb047a1447190c98e",
    "old_sha256": "859fdad3d615777cabb2bac085f9f070445db99531a829ba200b91fbd0c014f5",
    "new_sha256": "4192a678c61efd0a482b52424dfdf520e816af5d956cd260fe8e9f9f28331c26"
  },
  {
    "name": "SignedSquareEndCorrection",
    "old": "67c8a899bcf2ba29f04e13bab8d820601d3ecdbf",
    "next": "e69eaf60b52d43256df98832ea1f2f61350f1ce2",
    "old_sha256": "bdcae6b5f6283f5853558124ebcd9e249f87f570efc7fdccda153a26c695e7ab",
    "new_sha256": "eeda97f3324577f9dc994c889e69b84194d1bb045a4a9f99531eeb68486c2fcf"
  }
]
```

## PolygonClassInclusionCriterion

The private homology-to-opcycles cancellation proof removes only the final redundant zero_comp in the hHomology rewrite; the compiler showed its target was already 0=0. The ambient identity proof now names CategoryTheory.Functor.map_id explicitly. The induced cone map is the same mapComplex, with its literal Arrow.homMk' bound to α. Instead of relying on typeclass reduction of the arrow projections, the proof supplies QuasiIso α.left, QuasiIso α.right, Mono(α.left.f 0) and Mono(α.right.f 1) with explicit change statements and the original hQuasi/hZero/identity. Plain named have statements replace the old haveI/letI proofs, matching the diagnostic's style requirement. The proof explicitly identifies the degree-one τ₃ field of the degree-two short complex with f.f 1 before the unchanged opcycles argument.

Pinned APIs were read in full relevant sections: TauCeti/Algebra/Homology/HomotopyCofiber.lean at aa3cfad1274c06cff25f2b58848498b3c3f68d0f, blobb417ed72a2c91100d828483e6525f0d74378c787 (quasiIso_mapArrowHom and mono_mapArrowHom_f); Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean at fc4f59e577feb1a4956671bc04ac18aaaf8cd842, blobea15957f26a785353eea7dc8b23652fb74d39891 (shortComplexFunctor and homology/opcycles maps). Repository PolygonMapCore b24d2a28e22c9a354cccfceef9a2d8463409dd1e defines exactly the same cone map. No injectivity, closed-boundary, or new quasi-isomorphism premise is added.

## SignedSquareEndCorrection

The failed source-cube cancellation is normalized after the existing map_add/map_sub/signed-boundary expansion: a separate simp-only step expands subtraction and distributes negatives before abel. Keeping it separate avoids transforming a map's input subtraction before map_sub can expand it. The source-cube identity and its signs are unchanged: slice1=slice0+end1-end0. The underlying signed boundary formula was read at SignedSquareClassCore blob43292e6ac7e14d8fe3b0ed7792334f6ad85f42df.

The public definition squareHomotopyEnd could not access the private cubeEnd definition in its body. Its body now directly contains the exact same continuous coordinate map (τ,t)↦(τ,s,t); the private definition remains unchanged. This is a literal expansion of the old helper, so the intended public definition is definitionally the same, but the public definition body is NOT byte-identical. The future material-body audit must bind the new body. No public/private declaration kind or count changes. The first public theorem's final simpa opens both coordinate presentations. The final theorem now supplies all four lower/upper label proofs explicitly to each signedClass_congr call, resolving the four residual metavariable label goals shown in the full log. Complete output/input homotopy families are still required and neither endpoint correction is discarded separately.

## Invariants

Mechanical comparison confirms every public and private theorem/definition header is byte-identical, and every axiom-print/guard line is unchanged. All mathematical hypotheses, conclusion signs, integral coefficient groups, original maps and endpoint families remain exact. No axiom, sorry, admission, linter suppression, additional assumption or declaration-kind change was introduced. Executable acceptance remains subject to the original strict hosted gates and exhaustive material audit.
