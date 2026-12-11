# Original compact physical directional operator — author source review

**Status: UNCOMPILED research source.** This checkpoint contains no compiler result,
fresh audit, workflow, production owner, blueprint change, or completed gluing
claim. The action `continuation-maps--breaking-sliced-inverse` remains Open.

The source is `JainFirst/Pairwise/NativeCompactPhysicalOriginalDirectional.lean`.
Its exact source identity and the production inputs read are in PROVENANCE.json.
All production inputs are pinned to main
`916e927b6bdb9dde0f3dc155eb1594edf171711c`.

## Concrete result and original data

The public theorem is
`actualCompactRetainedChart_directional_rightInverse`. It takes the same
supplied original compact physical construction as production
`actualCompactRetainedChart_isFredholm): the symplectic form, admissible
continuation family and parameter, actual embedded branes, full input/output
Hamiltonian chords with their original flow spectral certificates, original
positive weight and full end jets, literal tube S, coefficient record C, section
Ψ, derivative L, actual sphere transport Ft with its certified tails, compact
readout T, length function, original trace-plane statements, and the exact
background/readout identities on the whole original radius.

The added input `Surjective L` is the original component's regularity property.
It is not a Fredholm, directional-inverse, commutator, or desired comparison
premise. Every proof-only original hypothesis in the new public declaration is
a declaration-local argument.

The conclusion chooses one actual bounded symbol M before every directional
slope a. It retains:

* its exact principal-plus-potential raw-jet formula;
* `stripJetOperator δ planes 4 M = L`, on the original weighted carrier;
* its exact longitudinal slot `M z (0,v,0) = v`;
* Fredholmness and a bounded right inverse of
  `stripJetOperator 0 planes 4 (stripDirectionalSymbol M a)`
  for each `|a| ≤ δ`.

The original weight δ, planes, S, C, Ψ, L, parameter, physical maps and
Hamiltonians are never replaced. Weight zero is the auxiliary directional
carrier used by the existing gluing analysis. There is no assertion that
translation or a directional gauge is an isometry/invertible on the original
weighted space.

## The actual Hamiltonian endpoint term is retained

The important new step is that the limiting zeroth coefficient need not vanish.
For each end p, define

```text
Jend(p,t) = C.principal (a₀, β(p,t), 0)
Zend(p,t) = D_x C.zeroth (a₀, β(p,t), x) at x = 0.
```

Production `C.exactTimeReference` derives smoothness, boundedness and one
coefficient decay estimate from the actual full background jet:
both `C.statePrincipal - Jend` and `C.statePotential - Zend` decay with
the original rate. It also constructs the actual time-dependent bounded end
symbol with both terms. The proof chooses the two symbols B(p), all endpoint
bounds and the coefficient decay constants before introducing a.

The two `NormalizedEndAttachment` records are constructed by the production
physical `exactCompactOneEnd` proof. Their gauges contain the true
Hamiltonian/connection cancellation; their `potential_cancels` fields are
identities for the actual Zend. The gap and all-slope transversality come from
the supplied full physical chord spectral realizations. No constant-chord
argument is used to discard a Hamiltonian Hessian.

The first private helper extends the existing signed endpoint inverse from the
two endpoints ±δ to every `|a| ≤ δ`. The only inequality is
`|a| ≤ δ < originalGap`. It invokes
`signedPhysicalEnd_isInvertible_of_exactNormalizedChord` with the unchanged
physical normalization and actual endpoint symbol.

For a fixed a, the second private helper defines

```text
Sa(z)   = C.statePotential(z) - a·id
Za(p,z) = Zend(p,z.t) - a·id.
```

It proves the literal equality

```text
Sa(z) - Za(p,z) = C.statePotential(z) - Zend(p,z.t).
```

Thus the original coefficient decay controls the actual shifted difference.
Neither potential is assumed small or zero. The proof gives each shifted
potential the derived bound `originalBound + |a|` and verifies the shifted
raw symbol by its almost-everywhere formula.

## Genuine frames, compact core, and original onto property

The proof obtains a depth from the actual shifted-difference decay. It builds
`SignedContinuationTimeEndFrame` values at normalization zero using the
literal original trace projections, their original idempotent ranges and
decay, the actual principal field, and the true shifted end symbol. The
endpoint symbol is invertible because of the preceding spectral argument.

`covariantDefect_of_actualPotential` then derives both covariant correction
estimates from the true potential difference and the actual near-identity
frames. It does not take the desired Fredholm or global operator estimate as a
premise.

The compact middle uses `exists_continuation_coreModel_of_one_actual_plane`
on one original Lagrangian plane and compatible actual complex structure. This
constructs a constant transverse model at auxiliary weight zero. It introduces
no new cap on δ, endpoint data or original plane replacement.

The actual shifted operator is Fredholm by
`continuation_isFredholm_of_exactSignedFrames`. Finally,
`exists_stripDirectional_rightInverse` uses the proved Fredholm result, the
original onto property, the exact longitudinal slot, and its existing dense
directional-target argument. This is the production route for a bounded
one-sided inverse; no inverse directional gauge is asserted.

## Concrete physical extraction is unchanged

The new public caller retains the production CompactActual geometry extraction
verbatim from `dsimp only` through the construction of both normalized-end
certificates. The 9,407-byte proof segment is byte-identical; its SHA256 is
`340ca5ac7df191bf10f52aa1b8dd4c808c8b036ad8aebdf4309dc511752eecf5`.

Consequently, all of these are still derived from the same original data:

* one common decay rate from the full physical end jets;
* actual full chord feature and certified sphere-frame jets at both ends;
* smooth original trace projections and literal endpoint tangent-plane
  identifications;
* the original ambient normalization/retraction and physical chord charts;
* the two physical normalized endpoint certificates through
  `exactCompactOneEnd`;
* the closed-strip principal identity for C and its actual tube.

Only the last assembly call changes: the new helper retains the true potential
and derives the entire directional interval, using the original onto input.
There is no zero-Hamiltonian substitution. The same theorem permits different
physical Pminus and Pplus, and uses each actual Hamiltonian chord flow.

## Construction retention and remaining selected-witness obligation

The premises are literal outputs of
`exists_fixedSphereProduct_nativeContinuationSection_withGeometry`.
Its original existential tuple contains S, C, Ft, hCert, T, the trace identities,
the full-radius readout and the background jet. This source consumes that tuple
as supplied; it neither obtains a replacement tube nor reruns that constructor.

However, `exists_actualCompactContinuation_regularChart_withReadoutGeometry`
currently packages only its `RetainedNativeChart` and six-field readout
geometry after using Ft/hCert internally. That final weaker output does not
retain the complete certified-transport tuple. This checkpoint does **not**
retroactively recover that tuple for an arbitrary previously chosen
`RetainedNativeChart`.

Likewise, the coefficient record here certifies the supplied L at its own
original chart centre. It is not automatically the derivative at an arbitrary
off-centre state x of an older selected chart. Attaching this result to such an
existing C,x requires the genuine same-state frame/operator conjugacy, or a
stronger *initial* constructor/selector which retains the necessary actual
certificates. No equality of unrelated Classical.choose witnesses is claimed.

The complete cylindrical initial weight already supplies the physical
EndSpectralRealization fields for compact physical members at the original δ.
No additional spectral cap is needed for those certificates. The selected
compact and final-frame branches still require their literal full-chord and
brane identifications; the noncompact incoming/outgoing specialization at
551cb is a separate result and is not substituted for this physical model.

## Scope and source checks

Source inventory: one public theorem, two private theorems, no new public
definition or structure. The public inputs/conclusion are written directly.
The two private helpers are proved from structural physical inputs; neither
contains a desired inverse/Fredholm input. The first helper omits only the
unused private ProperSpace instance, retaining the finite-dimensional original
normed fibre.

The author checked complete production API statements for the exact state
operator, endpoint normalization/inverse, exact time reference, actual signed
frame and defect, compact model, signed global Fredholm theorem and directional
right-inverse theorem. Hash test vectors and an earlier immutable source hash
were checked before source pinning. The unique proposed logical owner and
isolated research branch were absent at preflight.

No Lean parser, elaborator, kernel, linter or fresh audit has run on this source.
Elaboration and section-instance behavior still require the controlled
compiler gate and its exhaustive declaration audit. The source is intentionally
isolated; no existing production file, manifest, controller, selector, paper or
action status is changed.
