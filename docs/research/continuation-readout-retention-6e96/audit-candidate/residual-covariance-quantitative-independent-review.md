# Independent quantitative review of actual ordinary-splice residual covariance

**Result: PASS for the source mathematics and inspected APIs after the separately recorded proof-local normalization. UNCOMPILED: no Lean execution, actual audit output or formal acceptance is claimed.**

## Exact review scope and repair history

I read all 817 lines of the two final modules at `5cbbdccb59a0d003aa8e0c1a0b59acbf56858d95`, under `docs/research/continuation-readout-retention-6e96/residual-covariance-candidate/`.

| Logical module under JainFirst/Pairwise | Original lines / bytes | Original SHA256 | Git blob |
| --- | --- | --- | --- |
| NativeContinuationPreglueOrdinaryReaderCorrectionBound | 379 / 21073 | `0d925b1975903fea8d54fff1f5eea8d1a0d3e19a33286939812f7a8f3a4f00b6` | `a8e0921fdc243c2e91c5539b4a29de41f7434f73` |
| NativeContinuationPreglueOrdinarySpliceCovariance | 438 / 26723 | `fc0304ae0674341b79e8fb6752216fc26bf0bda9587bd52362551b8a27f2db8e` | `7a57ed738fc3de73902c0c203af2f552c1c737d5` |

The historical source is preserved. A static API review found a proof-interface normalization omission in the positive splice theorem. The existing off-centre producer returns its five geometric hypotheses with source point `z - (R,0)`; the new consumer writes `z + ((-R),0)`. The original producer explicitly normalizes product negation and `-0`. The pinned real negation/zero implementations have hidden bodies, so a consumer should not rely on reducing this equality by unfolding.

The separately verified repair at `e823536c721fadf7e69dc0f439891f0e05f520db` adds exactly

```lean
simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero] at hDomain hPoint hGerm hMFrame hNFrame
```

immediately after the positive proof's `obtain`. Removing this one line recovers every original implementation byte. The corrected splice source is 439 lines, 26,815 bytes, SHA256 `986abe59ea72c5b2232fe5d807c1497426ffb808f4ca2fd2150dba4ff6e6ed9c`, Git blob `263d02ebc5eef57c9228a552116444fdbfef6daa`. Every theorem header, hypothesis, witness, constant order and dependency remains unchanged. The corrected source is a separate copy under `residual-covariance-positive-shift-candidate/`; the original six-source directory remains unchanged. The reader-bound module and first four covariance modules are unchanged. This is a static source/API repair; no compiler failure was reproduced or claimed. The relevant hidden real-number implementations were also fetched directly at pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, in `Mathlib/Basic/Real/Basic.lean` (Git blob `ff65dc47a6be2cc613383b61d942526cd895ce3d`).

[Original six-module package](https://github.com/gexahedron/unit-vector-flows-lean/tree/5cbbdccb59a0d003aa8e0c1a0b59acbf56858d95/docs/research/continuation-readout-retention-6e96/residual-covariance-candidate). The first four modules have their separate independent review at `b0c47f5aeacc9d75e9afd7a18af24b73ad22e66b`, report SHA256 `2ff38d9787fe53dfb727333b32c7830dd7c5f56d7423efe9bb96e4d4875bf327`.

These two modules add seven public theorems, one public definition and three private helper theorems, plus five local instance commands. The complete six-file source inventory is therefore 24 public theorems, six public definitions, four private helper theorems and ten local instance commands. Actual generated declaration and axiom counts remain unknown until an audit runs.

## 1. A derived common-reader bound before any neck

The ordinary common-metric reader is the literal Gram left inverse of the original finite spatial vertical derivative. The proof uses the original compactified feature carrier, the existing open coefficient domain and the original `CompletedPhysicalSection C`. It chooses

`r = min(C.tube.radius / 2, ρ / 2)`

inside the domain supplied by `exists_mixedStageCompatibleCoreSpatialCoefficientDomain`. The carrier times the closed radius-r fibre ball is compact and lies strictly inside the reader's smooth injectivity domain. Continuity of the full reader derivative supplies a uniform operator-norm bound. Restricting that derivative to the fibre direction uses the actual inclusion `(0,v)` and the product maximum norm, so no unexplained inclusion constant is omitted.

The resulting nonnegative bound is chosen before every source point and therefore before every source translation. The radius is an auxiliary estimation threshold. It neither replaces the original tube nor changes the full original-radius membership required by recovery.

On the preglue side, the existing compact fixed-feature reader estimate already gives one constant before every centre and every admissible W. The new code reuses that exact production candidate contract; it does not assume a neck-uniform frame or coefficient norm.

## 2. Both corrections use the same actual residual

The private zero-displacement identity retains the actual ambient Hamiltonian residual. The word zero here refers to the displacement and its derivative slots, not to the residual value. The native pair formula puts this residual in the actual vertical tangent image, using the explicit original height Hamiltonian identity.

At an actual continuation plateau, the preglue ambient residual is identified with the inclusion derivative of `continuationNativeResidual K centre z`. Differentiating the reader equality on the original fibre ball identifies the preglue correction with the existing `preglueReaderResidualCoefficient`.

For the ordinary tube at the recovered full jet, the proof uses the full local physical source germ. That germ identifies both source derivatives of the actual maps, hence their entire ambient residuals. It is not replaced by equality only at z, and neighbouring points are not required to remain inside the closed splice window. The exact-data premise is needed at the displayed source point to identify the resulting preglue residual with K's native residual; the physical derivative comparison itself uses the full source germ.

Consequently the ordinary correction is the fibre derivative of the common-metric reader applied to the same physical residual. No zero equation and no equality of arbitrary native-reader ambient extensions is inserted.

## 3. The complete correction norm

Writing Rphys for that actual ambient physical residual and M,N for the actual opposite finite frame fields, the two derived bounds are

`‖Epre‖ ≤ B₀ ‖Rphys‖`,

`‖Eord‖ ≤ B₁ ‖Rphys‖`.

The second bound is checked directly from the norm of the fibre derivative and its flipped bilinear evaluation. The source keeps both frame factors in the transported ordinary term. The triangle and operator-norm inequalities give, for every raw jet j,

`‖Epre(j.value) - M(Eord(N(j.value)))‖`

`≤ Breader (1 + ‖M‖ ‖N‖) ‖Rphys‖ ‖j‖`,

with `Breader = max(B₀,B₁) + 1`. The value projection has norm at most one for the actual product norm. The proof includes the nonnegativity factors required in every multiplication inequality.

The quantifier order is correct: r and Breader precede centre, W, shift, ξ, z and the raw jet. The theorem still explicitly requires the actual local recovery germ, original-radius membership, local smoothness and a point in the literal exact plateau. These are geometric certificates, not a hypothesized covariance conclusion or error bound.

## 4. The actual negative and positive splice estimates

Each public theorem first obtains Q and the original complete local recovery/frame certificate tuple from the existing actual off-centre theorem. It returns that same Q. The later reader threshold only makes the already recovered displacement small enough for the compact estimate; Q, C, W and the tube radii are not replaced.

The private physical-residual estimates derive matched end jets from the original `EndpointRateSupplier` at δ and the original exact collar. They convert those jets through the original chord-flow coordinates and apply the production actual ambient-residual estimate. The negative and positive tail directions, Hamiltonian chord, inclusion and source translations match their original definitions.

Let rateFrame and ratePhysical be the independently obtained positive rates, both strictly above δ. The final rate is their minimum, which remains positive and strictly above the same δ. On eventually nonnegative necks, both original half-neck exponentials are bounded by the common one. No new relation between the two independently selected rates is assumed.

The frame theorem already controls the value plus full source derivative of M and N by Bframe. Therefore their value norms have product at most `Bframe²`. The error constant is fixed as

`Berror = Breader * (1 + Bframe²) * Bphysical`,

and the final constant `max(Bframe,Berror) + 1` also retains every previous state, frame and drift estimate. All choices precede the eventual R quantifier and every proof `hR : T.start ≤ R`. The only extra eventual threshold enforces the derived compact estimation condition on ξ.

The actual continuation plateau comes from `(T.preglue_at.at_length R hR).splice_exact` on the literal negative or positive splice interval. The actual centre is connected through `W.centre_map`; the proof does not substitute an unrelated map. The old local certificate tuple is retained: original-ball membership, actual coefficient-domain membership, pointwise and neighbourhood physical readback, smoothness and first-jet decay of ξ, actual frame compositions, both inverse identities, smoothness and uniform first jets of M,N, and their exponential drift from the centre readouts.

The appended assertion is the full raw-symbol defect, for every j:

`‖Lpre(j) - M(Lord at (ξ,D_t ξ) (stripFibreJetField N j))‖`

`≤ B exp(-rate*R/2) ‖j‖`.

The complete four-term ordinary symbol and the derivative terms in `stripFibreJetField N` remain present. The signs of the two correction terms are those established by the four-module covariance core.

## Inspected dependency contracts

I directly checked the production coefficient-domain theorem and its compact-feature/open-product conclusion. I checked the exact native residual identity and uniform preglue reader bound in `NativeContinuationPreglueReadoutResidualBound.lean` at `2a7ff96c61da7a23836c93b6dba507154f5fedbf`, SHA256 `34e4a9478a728c04354b123b8cdf80eebd41cc19627e949a0be40c52c428ae4e`, Git blob `33dfafae8ea2948e8ff381de17c7a1cd8f04742d`.

The actual physical exponential estimates in `ContinuationPreglueResidual/Compact.lean` at that same production source have SHA256 `75230c719701152b30d86e8c45857ed3abb2efab15b2b03fba67a2afea222497`, Git blob `d31bf32892785d1cf5fc04c5a0230d5d17ae6eb0`. Their original coordinate-tail hypotheses and negative/positive argument order match both new private wrappers.

The reused off-centre certificate source remains SHA256 `33bcd067c033f7de3e71d1a9ad4b0a1d89d86af306feecddf296327e6df97b65`. The added original hH premise is explicit. Apart from making previously surrounding implicit chord/coordinate binders local to each theorem and spelling the positive shift as addition of −R, the prior geometric conclusion is retained before the new coefficient estimate. This is a semantic/source-contract comparison, not a claim of textual header identity with the older theorem.

## Exact remaining integration scope

These theorems are on the fixed-width windows `|s ± R/2| ≤ 1` and at open-strip points. The full local source germs used by their proofs are genuine neighbourhood germs, but the conclusions do not extend the norm estimate to a growing patch or to both boundary lines. They compare with the ordinary coefficient at the recovered off-centre state. The already reviewed finite-coefficient drift theorem is still needed to compare that state with the original ordinary centre coefficient.

The result is a local finite-symbol estimate. It does not establish a completed weighted intertwiner, a weighted translation isometry, an ordinary sliced right inverse, a phase condition or a global cutoff argument. The original δ is retained; the rate-gap claim is not a license to identify different translated two-sided weights. No change to the paper is inferred from these local adapter obligations.

## Reusing the existing boundary recovery theorem

A read-only integration check confirms the precise next route. At `d9f78364c73ef0cad30deb0d00dab165621400d4`, `JainFirst/Unconditional/StageRegularity/Readout/ReverseTrace.lean` is SHA256 `06f3150478b5421d06de59aaabf26984bfae8d687bb42fdb518233263c72681f`, Git blob `d28d77273fb08f7713d4031e9918e3f6976d895f`. Its public `exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius` accepts any same Q with:

- the original compact-tube equality and original tube radius;
- a positive ambient recovery radius ρ and a feature neighbourhood U containing the full compactified feature carrier;
- continuity of Q on `U × ball 0 ρ`;
- Q equal to zero at all centre features;
- global compact recovery, including original-radius membership and exact physical readback for every compactified source point and every sufficiently close physical target.

It returns one positive ε ≤ ρ that works uniformly across both entire boundary edges. Thus it can be applied to the original canonical Q, with no new inverse-chart or reverse-trace construction. The new closed-strip ambient value estimate can make the original physical difference strictly smaller than ε for all sufficiently large necks on the intended overlap. Together with the original boundary-brane identification, this yields membership of the recovered coordinate in the exact ordinary moving trace plane. The existing `spatialFiberBoundary_tangentAt` is then the appropriate native tangent-plane step, to be combined with the actual preglue centre-frame boundary data.

There is a real witness-retention requirement. The proof of `exists_originalOrdinary_regionalRecovery` obtains `ρ, U, Q, hρ, hU, hKU, hQ, hZero, hRecover` from the original canonical producer, but its conclusion keeps only Q and local interior recovery/first-jet consequences. An already selected witness from that weaker existential cannot simply be endowed with the discarded global certificate. A prospective stronger recovery constructor must retain those same hypotheses when Q is first chosen, invoke the existing reverse-trace theorem before discarding them, and thread the resulting same-Q boundary certificate through the later wrappers. This is an integration requirement; it is not silently claimed by the reviewed local covariance theorems.

[Existing reverse-trace implementation](https://github.com/gexahedron/unit-vector-flows-lean/blob/d9f78364c73ef0cad30deb0d00dab165621400d4/JainFirst/Unconditional/StageRegularity/Readout/ReverseTrace.lean).

The source mathematics passes after the bounded static normalization above. Fresh compilation of the exact package and its dependencies, exhaustive actual-origin auditing and actual emitted-contract/evidence review remain required. No compiler, cache, workflow or production-source mutation was performed by this reviewer. The full continuation breaking sliced-inverse action remains Open.
