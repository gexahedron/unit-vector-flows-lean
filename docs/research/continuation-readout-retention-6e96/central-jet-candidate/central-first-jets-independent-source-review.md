# Independent source review: actual central-collar first jets

**Result: source/API/mathematical review PASS for the two modules below. Both remain UNCOMPILED. This review is not a kernel receipt or acceptance of action #213.**

## Immutable scope

The author checkpoint is `faa997857d1ffc7dbd907a4aa8b23eec1db29d0f`. The reviewer read both complete files, independently compared the local intertwining theorem with its production predecessor, and inspected the production coefficient and residual interfaces. The reviewer did not author these two proof files.

| Module | SHA256 | Public statements |
|---|---|---|
| `JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining` | `a984e113eae825702e9ddd84071b090c1db884edc1a78bc290d1439e63de2f0e` | One local Hamiltonian first-jet intertwining theorem |
| `JainFirst.Pairwise.NativeContinuationPreglueReadoutCentralJet` | `b620d41169895ffb7bda9aafea3d8372e6084e4b9ff3b43c461d88aaa028df63` | Negative and positive actual central-collar identities |

The second file also has two private assembly lemmas. The separate general residual product-rule module is outside this review; it has an independent review by the evidence reviewer, source hash `9bf722dba2a4f24aaa0a551b9a096692b1f29944ae1a29b03b3f7182c980ba66` and review hash `952d45a3755396d9b4244b697d4680375ff663031eddb4a19cd512d3ac63b84a`.

## Production dependencies inspected

The following production bytes were read in the exact corrected Regional source checkout `823065e09d10b0251c770b0f399ce9424fd15f50`. Their hashes agree with the author's immutable dependency record.

| Source | SHA256 |
|---|---|
| `SpatialTubeHamiltonianIntertwining.lean` | `ea76919bf3302d78700804210707e881d14010bbb9920e1b41cd8ec229f23447` |
| `SpatialTubeCoefficientFirstJet.lean` | `c407634a5f63ea4b34326069ccb5dba091194d9ec526a25db7cd0256fa35f9a7` |
| `SpatialTubeHamiltonianFirstJet.lean` | `42924bb011d7eb959f50cefa09853a1b918728083319839e0e3726dd963c941a` |
| `ContinuationBreakingFrames/Interfaces.lean` | `04f4bdb0a04c9dc6ab9d2c74dd3386af1197c75d10a0d850a31817c57d85aeee` |

The continuation point-frozen coefficient helpers were inspected in the previously reviewed source `NativeSelectedContinuationReadoutGeometricJet.lean`, hash `2e9dc74db2595da2526075b1a1a668ffca832d64eb6f97b7a6b841c6bb4ac9bf`. The actual physical germs and strict-central residual-zero facts come from the previously independently reviewed actual-collar module, hash `54d92be1f13c091c6e180fd1696fda37fa0c07dc651428738af18a44398f68d2`.

## Local geometric intertwining

The production predecessor assumes physical equality and actual frame equality on the entire closed strip. The new theorem replaces precisely those two global premises with neighbourhood germs at the differentiated open-strip point. Its global smooth coordinate fields, original fibre-ball membership, differentiability of the actual frame field, nondegeneracy, boundaryless setting, and two pointwise zero-residual premises are retained.

A complete theorem/proof diff was inspected. The changes are limited to the local physical/frame premises and their uses: point evaluation through `self_of_nhds`, explicit point/frame facts in the private calculation, intersection of the genuine neighbourhoods, and construction of the common coordinate-map germ. The coordinate-tube derivatives, inverse frames, Hamiltonian sign, common-coordinate linearization and final `framedFirstJet_change` call are unchanged.

The proof uses one actual partial chart around the common physical point. It derives `(U' w).comp (F w) = U w` as a neighbourhood equality, together with the actual inverse-frame identity at the point. These are sufficient for differentiating the frame relation. Equality at a single point is never substituted for equality of derivatives. Both source derivatives of the frame field remain in `stripFibreJetField`.

The two zero premises hold only at the chosen point. This is exactly what the production Hamiltonian first-jet calculation uses to remove the derivative of the inverse frame multiplied by the residual. The theorem does not assert that the preglue is a solution away from that point.

## Reading the actual preglue coefficient germs

The private `preglueCoefficientFirstJet_eq_pointFrozen` lemma reads the literal fixed principal and zeroth coefficients of `W : FramedSectionAt ... A centre`. It obtains differentiability from the original open coefficient domain and the original fibre ball. `W.background_mem` and `A.backgroundSet_subset` supply the domain membership. `W.tube_radius` identifies the two existing radii; no smaller radius or replacement tube is selected.

Both `W.principal_native` and `W.zeroth_native` hold for every displacement in that ball. The proof restricts these equalities to a neighbourhood of the actual displacement before differentiating. This discharges the full fibre-germ premises of the existing `spatialCoefficientFirstJet_eq_shiftedPairFirstJet`; equality only at the preglue centre would not suffice.

The auxiliary Hamiltonian datum freezes the original continuation data at the chosen source point. It is used solely to calculate a state/fibre derivative there. Neither the continuation family nor its selected parameter is replaced, and the proof does not claim an auxiliary PDE away from that source point.

## Actual central-collar assembly

The component is the same `C` at the same `x`, with the actual certificate `C.tube.map x = w.map`. Its smooth coordinate field comes from `g.atNativeSolution` with the same full end jets. The preglue is literally `W = T.frames R hR`, used at its original centre zero. Its coordinate field is `W.tube.fullBoundedValue 0`, and linearity makes that field zero.

The component-to-preglue field is the previously defined concrete Gram readout expression at continuation shift zero. Its smoothness is derived from the fixed readout/compactness construction. It is not an arbitrarily supplied differentiable frame. On the actual collar germ it is identified with the original geometric frame composition using `componentToPreglueReadout_eq_frames` and the original tube-frame identities.

The component residual vanishes by `w.equation` at the unchanged current parameter. The preglue residual vanishes on the strict central region by the original preglue certificate's `off_splice` consequence, already proved in the actual-collar package. The public negative and positive wrappers discharge both private local premises from these original retained data.

The negative region is `-(R/2)+1 < z.1`; the positive region is `z.1 < R/2-1`, always with `z` in the open strip. These strict inequalities supply neighbourhoods. No claim is made on the splice window or on a closed boundary point where such a neighbourhood would not follow.

The final symbol contains all four terms:

```text
j_s + G(q,v) j_t + (D_v G(q,v)[j_0]) v_t + D_v F(q,v)[j_0].
```

At the component, `v` and `v_t` are its actual off-centre coordinate and transverse derivative. At the original preglue centre they are zero. The transported raw jet contains `M j_s + (partial_s M) j_0` and `M j_t + (partial_t M) j_0`. No third coefficient term, frame derivative, or residual-dependent term is silently dropped.

## Quantifiers and limits

The public statements retain the same family member, chart, state, representation certificate, weight, boundary tracks, branes, full endpoint paths, fixed coefficients, neck and admissibility proof. There is no additional parameter or chart choice. The original chart's reference parameter is not identified with the current family parameter. The local pointwise conclusion does not require a new sign assumption on the weight.

These are pointwise central-collar symbol identities. They do not establish a global preglue equation, the complete splice coefficient estimate, ordinary-endpoint comparison, a completed localized operator identity, cut/patch estimates, phase-column defect decay, or a uniform sliced inverse. The ordinary endpoint's index-one operator, translation kernel and phase remain separate. The later residual-reader estimate requires its own independent review.

No mathematical mismatch with the stated bounded goal was found. Inspection of the current manuscript's continuation discussion at `58abe02da7f225570adffc57046f083269e20a33` found no explicit frame-change or residual identity contradicted by this calculation, so this review does not justify a manuscript correction.

No Lean/Lake compiler, new axiom audit, or fresh gate was run for these files. No production, blueprint, controller or accepted evidence was modified. Source/API review is a prerequisite to, not a substitute for, kernel acceptance. Action `continuation-maps--breaking-sliced-inverse` remains Open.
