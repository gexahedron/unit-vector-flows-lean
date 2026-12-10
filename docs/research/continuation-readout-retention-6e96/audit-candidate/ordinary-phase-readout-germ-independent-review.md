# Independent review: original physical phase and the same recovery germ

**Result: PASS for the finite fibre-germ mathematics and the inspected API applications. UNCOMPILED: ancestor elaboration work and integrated kernel validation remain outstanding.**

## Immutable scope

Reviewed `33dffbcfa4b107bf3f07b4faaf8a9a36fce90a41`, logical owner `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhaseReadoutGerm`, under `docs/research/continuation-readout-retention-6e96/ordinary-phase-readout-germ-candidate/`.

Implementation SHA256: `d9c56d1339e4b27ec02585d4bd0b71ec74f4aa5941741b5550db5aee497bab21`; Git blob: `7d27cf57cc9c05c326f9ed5cb8d260325af4dfda`; 25,399 UTF-8 bytes and 457 LF-terminated physical lines. I read the complete source, README and provenance. The explicit source inventory is seven public theorems, one exposed definition, one private theorem, one named local proper-space instance and the local Fact instance. Actual generated declarations have not been observed.

## Same original recovery and radius

The input retains the original completed ordinary section `C`, its frame, numerical weight, full tube radius, the same recovery `Q`, and its original global recovery certificate. The theorem does not manufacture the missing certificate for an arbitrary previously weakened witness.

At the ordinary centre, the global recovery certificate places `Q(feature,0)` in the original tube ball and identifies its actual physical image with the original centre. The literal zero coordinate has that same image by the original compact-tube equality. Injectivity on the original ball therefore proves `Q(feature,0)=0`. This uses neither a new recovery choice nor a reduced chart radius.

## The actual nonlinear fibre germ

For the supplied preglue section `W`, source shift and actual ordinary collar point, the definition `ordinaryPhaseFibreRecovery` applies the same `Q` to the actual preglue readout minus the original ordinary ambient centre. The physical-point equality is explicit at this stage.

The proof fixes the source point and considers two genuine finite fibre maps: the preglue readout `J(v)` and ordinary ambient readout `H(v)`. Their smoothness and the original global recovery certificate imply, on a neighbourhood of zero,

- the recovered coordinate lies in the original `C.tube.radius` ball;
- `C.tube(z+shift,f(v)) = W.tube(z,v)`;
- consequently `H(f(v)) = J(v)`.

The neighbourhood is derived using continuity and the positive original ambient recovery/readout radii. This is a local variation neighbourhood; it does not replace either geometric tube radius.

Differentiating the actual germ gives `Vord ∘ Df(0) = Vpre`. The ordinary coefficient-domain membership at the literal centre is obtained from the original compact tube. Applying its genuine Gram left inverse then identifies `Df(0)` with the existing reverse finite readout `N(z)`. No derivative of a guessed coordinate transition, no bounded-frame premise and no zero-residual premise enters this argument.

## Original reference inverse and actual forward frame

The reference chart `Π`, offset `a₀`, alignment `e` and positive reference radius remain supplied inputs. The explicit calibration concerns the original component tube:
`Π(w−a₀,v) = (w−a₀,C.tube(w,e v))` on its stated reference ball.

Because `f(0)=0`, continuity places `e.symm(f(v))` inside that same reference ball on a neighbourhood of zero. The calibration and actual physical recovery then give the reference inverse identity
`e(Π.symm(w−a₀,W.tube(z,v))).2 = f(v)`,
together with actual target membership. The proof uses the partial diffeomorphism's source, image and left-inverse properties with the correct equality orientation.

The pinned `HasFDerivAt.congr_of_eventuallyEq` expects the new function equal eventually to the old differentiated function. The candidate supplies exactly `read =ᶠ f`, so the derivative transfers in the correct direction.

The first derivative of this actual reference reader is `N(z)`. Composition with the actual forward finite readout is therefore the identity by the first component of the existing two-sided inverse theorem. The forward frame may vary with the source point. No constant-frame neighbourhood is assumed.

The subsequent theorem proves that the literal globally supplied recovered field has value zero at this actual ordinary point, then substitutes only that pointwise value into the finite forward expression. It preserves the original recovered field; it does not replace it globally by the zero function.

## Signed actual collars

The two final corollaries obtain the physical-point equality from the original negative and positive production `beyond` facts for the same `T.frames R hR`. The source shifts remain exactly `+R` and `−R`. The positive theorem explicitly converts subtraction to addition of the negative shift in its physical point and reference-calibration facts, and retains the positive recovery field's original subtraction definition.

The hypotheses are genuine far ordinary-collar inequalities. The file does not infer this physical conclusion merely from a weaker scalar cutoff plateau. Establishing the uniform collar threshold over a compact phase support is a separate step, correctly identified in its README.

## Inspected API bindings

| Input | Immutable Git blob |
| --- | --- |
| Frozen typed-domain OffCentreReadout at the `fdf983` snapshot | `eb0be8654f76f7433dc948b3cb60d2e8ff56f179` |
| Production NativeTrinePhysicalPhaseSlicesPhysical at `823065e09d10b0251c770b0f399ce9424fd15f50` | `b6d8e93ccbb2e983a3d3f9f8ffb663de57d804cb` |
| Production ContinuationBreakingSlicedInverse.PhaseAttachment at the same baseline | `d03f34616a9c2f29cf0a29d4c8b794f3a8b66336` |
| Mathlib FDeriv.Congr at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | `c9153f91a09fff3b4f4f3d4fa98b2b8a88b6bf4d` |

The actual forward field is destination/pre-glue reader composed with the ordinary vertical derivative; the reverse field is the ordinary reader composed with the preglue vertical derivative. Their production-style inverse theorem therefore has precisely the `N ∘ M = id` orientation required here. The physical phase integrand applies the supplied alignment to the inverse reference fibre coordinate, matching this candidate's reader convention.

## Actual retained phase record

I additionally inspected the production record at `ddf9be6c554ab60181fd0a97709930fd7aa34159`. `ContinuationPhysicalPhase/ReferencePhase.lean`, Git blob `ff6991a991a512a87ba6aa12d525920748017118`, retains the full source equality, graph equality with `augmentedTube S`, physical centre equality, and normalization of the original test against `S.frame` applied to the physical longitudinal derivative of the end strip.

The concrete negative and positive records in `ContinuationPhysicalPhase/CompactPhase.lean`, Git blob `4bc6dcc539e97b1ab5f389447cbb0adc3856c061`, instantiate that `S` as `(T.frames neck start_le).tube`, with offset respectively `neck` and `-neck`. It is a fixed earlier-neck tube of the same retained preglue family. It is not indexed by an arbitrary ordinary completed section `C`.

Consequently the present candidate's calibration to the component tube `C.tube` remains an explicit conditional premise. The actual retained phase record does not supply that calibration merely by referring to the same physical component. An attachment to the original phase must instead justify the relevant variable frame/readout relation to its actual `S`; no equality of these chart choices or constant transition follows from this review.

## Remaining attachment and validation boundary

This file assumes an explicit original component-reference calibration for the same `C`. It proves no existence or retained-record identity supplying that calibration for an unspecified earlier continuation phase. It also does not establish a completed-source derivative of the phase integral, uniformity of the variation neighbourhood over a compact support, or a whole-region linear pullback. Pointwise germs alone do not establish those claims.

The original mathematical inputs and conclusions have coherent types at the intended interfaces. The frozen off-centre/recovery ancestors still have their separately recorded uncompiled domain, binder and normalization obligations. This review does not certify those imports or predict successful elaboration of the signed wrapper simplifications. They must be checked in an integrated compiler gate.

No source, phase, kernel, alignment, radius, weight or recovery was changed by the reviewer. The complete breaking-sliced-inverse action remains open.
