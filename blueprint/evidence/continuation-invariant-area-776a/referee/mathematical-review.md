# Independent mathematical and manuscript review

Reviewer: `gap_scout`, 7 December 2026. This review is independent of the
source work in all four implementation roots. The separate `Check.lean`
consumer is the reviewer's work.

**Current verdict: mathematical source review and all nine fresh strict
native Lean checks pass for the stated finite-chain invariant-area scope.**
The final independent evidence decision and its exact executable-report
digest are recorded in `mathematical-acceptance.json`. The broader
class-identification action remains Open.

## Reviewed source snapshot

| Source under `JainFirst/Pairwise/` | SHA-256 |
| --- | --- |
| `NativeContinuationEndpointInvariantAreaSides.lean` | `38af6559bdd1f4325f4a13bbc2b913a066dddd6e51d2c976a7768c827ad0db29` |
| `NativeContinuationEndpointInvariantArea.lean` | `b5da33c59a265f88e2c35b7f788de19b5d04ddfb2bd1cfbd92007b53eb77753c` |
| `NativeContinuationEndpointInvariantAreaBranes.lean` | `5c3c2fbfd97c34241de1d6bf3c60beba885b34b9f58a2aebbf38a62500a87e63` |
| `NativeContinuationEndpointInvariantAreaApplication.lean` | `09dc2b98faa614c97f36200709966541d9bdc5ea6847e004d68e1a3979275c56` |
| `NativeContinuationEndpointInvariantAreaAudit.lean` | `87cf9b55b4344244bc4311240a93e7a4cc26ec5f48c3c8fc8a3f1a542823fa43` |

The independent consumer `Check.lean` has SHA-256
`0270db680709ba28dfc2a5948e22664fcddc60ae2c00bfe02f955e9a45205cc9`.
All listed source bytes match the published final proof-source commit
`dff809c6783ff06ebd6902626c916cfdb4ba4b58`. The three fresh prerequisite
sources are separately pinned by the executable review.

The current side-chain snapshot includes independently reviewed
elaboration repairs: the one-side construction takes its support set
directly, the unused ambient manifold instance is omitted from the
side-chain module's general variable scope, and the three square-chain equalities are explicitly
normalized to the existing signed lower/upper triangles. These changes
preserve the six original side maps, their parametrizations and signs,
and the exact capped ambient chain.

Resumed review by `review_recovery`, 7 December 2026: the first actual native
Branes check exposed hygienic capture of `D` inside unparameterized local
notation and a projection-quotation precheck error. The repaired proof-source
commit is `f30293bb24f69727c4a0d4f14d2295bbf060309e`. Its parameterized
`Xₘ D`, `Iₘ D`, `nativeForm D` and `hω D` notation expands to the same
ambient space, model and product form and follows the already compiled
`LocalPairArea` source. The upper support is written with the explicit
`NativeInterface.V2.BraneData.support` projection. These syntax repairs
retain the intended theorem statements, hypotheses, native embeddings,
representatives, signs, witnesses and full endpoint paths; they add no
geometric assumption or linter/quotation bypass. The original source SHA-256
`582e4b11bd186537aa7dfe9fe1b8a2fb868926271caa1632f2e9d146fd1e914b`
and the failed native attempt's raw diagnostics are preserved separately.
The final repaired Branes source and the actual public-type/axiom audit
subsequently passed strict native compilation.

The second actual Branes attempt reached three `style.haveILetI` diagnostics
under `warningAsError=true`. The next proof-source commit,
`857ba70dcf7c78aeaa2afb6b341bb7dae5a24bee`, changes only the proof-local
`letI`/`haveI` keywords to `let`/`have` as requested by the compiler's linter.
The same chart, manifold and sigma-compactness witnesses are supplied to the
same area theorem. This changes proof-irrelevant inlining, not the theorem
statement, geometric inputs or conclusions. No linter is disabled. The
intermediate source SHA-256
`249c073f840a2f8d3d9001c608aa175b29685fe49f685ae5c0f7f07dd7484c8c`
and the second failed attempt's raw source and diagnostics are also retained.

The first actual Application check showed that the unspecialized simplifier
rule did not rewrite the native area term. Commit
`82f0febfbc213c8517eb67b17fa8d53a3e7580e1` changes only the two proof bodies.
Each proof retains the predecessor's exact cap record, `SewnReadbacks` proof,
full sewn readbacks and cutoff `N`. It derives a local equality `hClass k`
by applying the already checked native area theorem, with all original
geometry parameters explicit, to that same `caps.cappedWindow`. The identity,
limit and bound then follow by rewriting with this proved equality. The
relative physical-clock smoothness proof is the same expression as in the
statement. Neither statement nor any hypothesis, chart, cap, cut, parameter
range or selected family changes. The failed original source SHA-256
`9ea734179f965bea2e94b0afd5f61420d3333e583e1faa8278e7e2399695b673`
is retained with its raw native diagnostics. The repaired Application proof
and exhaustive audit subsequently passed fresh strict native compilation;
their exact receipts are checked separately in `executable-review.json`.

The first actual independent-consumer check found an ambiguous unqualified
`movingLowerTrack` because two opened namespaces provide that name. Commit
`ed1688fa419790b951eb6e8ffab4c2677a1a533e` qualifies that one input/output
track as `NativeCylindricalSelectedComparison.movingLowerTrack`, exactly as
in the original selected-relative theorem. All arguments, quantifiers,
conclusions and proof bodies remain unchanged. The independent axiom guard
correctly rejected the placeholder resulting from the failed elaboration;
neither guard is removed or weakened. The failed source SHA-256
`e4340195b835b5cc2b90b18b9cc0bd1f412d6d64175e46698bc40430e738fc96`
and its raw diagnostics remain historical failed evidence. The final third
consumer attempt satisfied both unchanged axiom guards and every strict
compiler gate.

The second consumer attempt elaborated both intended theorem heads with
exactly the standard three axioms, but strict compilation rejected the
unused name `hT` in its statement. Commit
`dff809c6783ff06ebd6902626c916cfdb4ba4b58` changes only that bound name to
`_hT`; the quantified hypothesis `∀ m, 0 ≤ T m` remains in place. The proof
still introduces it as `hT` and supplies `hT m` to the original relative
application. This is an alpha-renaming, not a change to the proposition or
an omission of the nonnegative-neck condition. The linter and both axiom
guards remain enabled. The second failed source SHA-256
`bbe79874002934fbe8a89a0ba848a075cfae617b149add7c3e00a8dc441a78d2`
and its raw diagnostic records are preserved without compiler-success credit.

## Mathematical conclusion actually established

For every actual `SmoothCappedWindow C` on the original fixed cylindrical
lower and upper branes, the native invariant area of `C.polygonClass`
equals the smooth integration cochain on `C.ambientChain`. The same
signed representative is used on both sides. The conclusion does not
require constant sewn endpoint paths.

Here `PolygonClass` has its repository meaning from
`JainFirst/RelativeEvaluationCore.lean`: degree-two labelled chains
modulo boundaries (`polygonComplex.opcycles 2`), with full end data
recorded by `PolygonClass.boundary`. The result does not assert that a
capped window is a cycle, nor replace its class by ordinary relative
homology. This is precisely why the invariant area can be attached
without an extra constant-end or cycle premise.

The selected one-way and relative applications replace the numerical
ambient-chain integral in the accepted endpoint construction by this
invariant area. Thus the original cap-difference identity, zero limit and
arbitrary eventual allowance apply to invariant area on the same caps
and cuts. Every new geometric input of the generic area theorem is
discharged in the actual native application.

## Source reasoning checked

1. The six side curves are the restrictions of the actual negative cap,
   physical window and positive cap to their original horizontal edges.
   Ambient smoothness and the actual smooth support embeddings supply
   intrinsic smoothness through `contMDiff_stripCap_labelCurve`. Smooth
   side-chain data are constructed, not hypothesized.
2. The smooth singular side chains have the literal original orientation
   and parametrization. The lower sum is `negative + window - positive`;
   the upper sum has the same piece signs and is negated on insertion
   into the relative chain. This agrees with the existing `squareSides`
   and `SmoothCappedWindow.polygonClass` conventions.
3. Boolean labels are transported bijectively to `Fin 2`, preserving
   their distinction and the original signed ambient chain. The proof
   uses `signedSquareClass_map`; it does not identify the two supports
   or introduce a replacement representative.
4. `areaEvaluationFamily_of_twoSmoothSides` applies to the constructed
   normal form. Its hypotheses are legitimate general geometric
   hypotheses, with two independently modeled boundary manifolds.
   There is no assumed target area equality or assumed class
   identification.
5. The native application reuses the established `pairArea` for actual
   smooth Lagrangian embeddings. Its existing support atlas,
   sigma-compactness, closed-form and zero-pullback facts are derived
   from the original native embeddings. No compactness assertion is
   made about the noncompact cylindrical supports.
6. The lower embedding is the original moved vertex brane on the
   outgoing planar profile. `originalMovedLower` is definitionally the
   final lower image of the specified original height datum. The upper
   embedding is the whole completed trace times the original untouched
   stage, and its range is the literal upper-brane support.
7. `NativeCylindricalEdgeFirst.edgeForm` is the same native product form
   used in the existing area character. No unproved form-transport or
   symplectic calibration premise appears.
8. The area character is fixed before a continuation parameter,
   solution, cap or cut is selected. The final applications preserve the
   established cap constructor's chart pair, witness order, physical
   maps and original packet weight.

## Selected-family quantifiers and endpoints

The final relative theorem retains the literal datum

```lean
translatedData Kfirst.family Ksecond.family bfirst bsecond T c
```

with both original comparison families, both selected base parameters,
all `T >= 0` and two independent components of `c`. The charts precede
the area allowance, neck, relative parameters and native solution. The
later cut index may depend on the solution. No uniform cut location,
upper neck bound, compact parameter replacement, new confinement
hypothesis or regularity premise is added.

Both relative cap centres use the starting boundary clock, as required
by the same-end round trip. The original complete endpoint maps and
the full sewn paths are retained. The generic chain theorem and native
application impose no constant-sewn-end condition.

The final proofs consume the existing endpoint correction theorems
directly and rewrite their ambient-chain integral by the proved native
area identity. The actual cap record and its sewn readbacks are retained
inside that rewrite. Independently selected cap records are never
identified.

## Independent consumer

`Check.lean` proves a diagonal-cut consequence for an arbitrary sequence
of nonnegative necks, arbitrary sequences of both relative parameters,
and a native solution at every sequence index. One original chart pair
precedes the entire sequence. One actual cap record is retained per
solution before the tolerance sequence is supplied. For every positive
tolerance sequence, it selects original cut indices `k_m >= m` whose
invariant-area correction has absolute value below that tolerance.

This checks a practical consequence of the full quantifier order and
uses the native fixed-brane area character on the literal capped class.
It does not assert a common cut or rate across varying solutions. Its
two theorem heads carry an independent enforced standard-three-axiom
guard. The final actual consumer run `recovered-consumer-3` completed
successfully with stable inputs and six fresh output bodies. Both theorem
heads printed exactly `propext`, `Classical.choice` and `Quot.sound`.

## Manuscript correspondence

The bounded manuscript review is bound to
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA-256
`f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.
Its relevant anchor is `eq:planar-collar-area`, including the subsequent
paragraph applying that identity on finite cuts with endpoint convergence
and fixed caps. This records the reviewed source snapshot, not an audit
of every argument in the manuscript.

The reviewed active manuscript's section 3.1 attaches the planar collar
while retaining the compact lower coordinate, calculates area on finite
cuts with endpoint caps, and then uses the area of the resulting
fixed-brane class. This contribution supplies the intrinsic smooth
boundary-chain and invariant-area attachment for that finite-cut step.
The original negative-cap, window and reversed-positive-cap orientation
is correct. No manuscript edit is needed for this bounded scope.

The later whole-strip class, equal-end difference, Maslov/index and
monotonicity arguments retain their separate formal obligations.

## Original action remains Open

The parent action `cylindrical-continuation-energy--class-identification`
asks to identify the relative class of the same entire collared and
capped strip. This contribution does not prove independence from cuts
or identify the capped finite-window classes with one whole-strip
class. The current transverse reparametrization homotopy varies the
vertical parametrization and still requires its separate full-path
class comparison.

No acceptance is granted to the collared Maslov/index comparison,
degree-area comparison, final energy estimate, compactification,
regularity, gluing or counts. The parent stays Open. The scoped result
derives the intrinsic smooth sides and the invariant-area attachment
from the actual native data; its original selected-family and
packet-weight hypotheses remain unchanged.

## Executable and artifact gate

All four implementation roots, three previously uncached prerequisites,
the exhaustive audit and the independent consumer passed fresh strict
native Lean compilation with warnings treated as errors. Each accepted
root has six retained output bodies. Five failed earlier attempts remain
separate diagnostic evidence and receive no compiler-success credit.

The actual audit covered 145 originating declarations from all four
implementation modules, including generated and private declarations.
It checked the 16 required public heads: 11 theorems and 5 definitions.
Every recursively encountered axiom belongs to `propext`,
`Classical.choice` or `Quot.sound`. This reviewer read the 16 actual printed
public types, including both selected-family applications and the native
same-representative equality. The default pretty-printer elides some proof
arguments and deep terms with `⋯`; this is not an unelided `pp.all`
transcript. The audit checks that the actual serialized types are closed,
and the exact source binding plus compiled independent consumer establish
the full witness and eventual-bound correspondence.

`executable-review.json` records the independent source, output, log,
direct-import, native-launch, closure-mapping and receipt checks. The
separate final mathematical acceptance binds that report's exact digest.
This document states the bounded mathematical review; it does not turn
inherited ordinary-cache records into fresh strict runs.
