# Initial ordinary recovery with both boundary traces

**Status: UNCOMPILED research candidate. Independent source/API/quantifier
review pending. This owner is outside production roots and manifests.**

The single public theorem
`exists_originalOrdinary_regionalRecovery_withTrace` retains the
construction certificates of one canonical recovery Q at the initial choice,
then derives its boundary-plane membership using the existing production
ReverseTrace theorem. It preserves the original completed ordinary section
C, its frame, tube, full tube radius and weight.

## Exact gap in the older interface

The immutable 8d7032 supplier `exists_originalOrdinary_regionalRecovery`
initially obtains

```lean
⟨ρ, U, Q, hρ, hU, hKU, hQ, hZero, hRecover⟩
```

from `exists_mixedStageCompatibleCoreSpatialRecovery`, instantiated at
exactly `C.tube.radius`. Its returned existential keeps only ρ, Q, B and
the regional property at points of openStrip. It does not retain U,
continuity/smoothness of Q on the feature/ambient domain, vanishing at all
centre features, or recovery over the entire compact square.

The production theorem
`exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius` needs
those discarded certificates for the same Q. Interior composition estimates
alone do not supply continuity or readback of Q at boundary feature values.
No extension of an arbitrary witness from the old weak existential is
claimed here. In particular, there is no assertion that a Classical.choose
of the old existential equals a choice from the stronger one.

## What the new initial supplier returns

The quantifier order is

```text
original C
  -> one ρ, U, Q, B, ε
  -> global construction certificates for that Q
  -> the original regional estimate for every shift/e/source point
  -> boundary membership for every side/s/nearby point.
```

The retained global certificates are exactly:

- ρ > 0 and an open feature neighbourhood U containing the whole original
  compact feature range;
- Q smooth on U × ball(0,ρ);
- Q equal to zero at every original centre feature;
- exact canonical tube recovery of every ambient-close sphere-product point
  over the entire compact square, into the original ball
  `ball 0 C.tube.radius`.

The old regional conclusion appears unchanged as a conjunct, with B > 0
chosen before every source shift and ambient difference. Its complete proof
body is byte-identical to the 8d7032 body modulo the indentation required by
the new conjunction. It uses the same production regional first-jet bound
and the same `ordinaryRecoveryCoordinates` definition.

The proof passes that literal Q and its retained hQ.continuousOn, hZero and
hRecover to ReverseTrace, with the original C.tube and C.compactTube_eq.
ReverseTrace supplies one ε₀ > 0 for both entire boundary edges. The new
supplier sets

```text
ε = min (ρ/2) ε₀.
```

Thus ε > 0 and ε ≤ ρ/2. Every point y on the literal stage brane, ambient-close
by less than ε to the original core at either boundary edge, is read by Q
into the original `C.planes side s`. There is no target trace membership
assumption: this is the derived conclusion. Membership of y in the physical
brane is the ordinary geometric input, exactly as in production ReverseTrace.

Only the ambient smallness threshold is reduced. The state ball remains
the whole original `C.tube.radius`, and the same B applies on the original
ρ/2 regional domain. The one ε is chosen before side, source coordinate,
source shift or neck length.

## Same-Q projection and selection boundary

For any witness of the stronger theorem, its ρ, Q, B, positivity and regional
conjunct give exactly a witness of the old weaker existential. This projection
uses the already supplied Q; it makes no new choice. The stronger constructor
calls the production canonical recovery supplier once and never calls the
old weak existential to enrich its selected witness.

Later clients must select Q once from this combined initial supplier and
carry all its conjuncts through the actual recovery/frame/trace argument.
Existing clients which independently select a weak Q are not silently
migrated by this theorem. A client migration must preserve the newly selected
Q explicitly through its old regional proof and the boundary argument.

## Intended attachment and remaining scope

On a shifted ordinary patch, the boundary conclusion is used at s+shift.
Hence it retains the original moving planes at s+R in the negative case
and s-R in the positive case. No constant-plane or translation-isometry
claim is introduced. A uniform closed-strip ambient value estimate gives
the additional eventual neck threshold needed for the single ε.

The result proves recovered-coordinate membership in both original planes.
It does not itself construct a completed StripFibreMap, prove a frame
composition identity, establish a weighted operator estimate, supply a
phase column, or close the two-sided inverse action. The actual preglue
boundary point must still be identified with the correct ordinary physical
brane on the chosen patch using the original collar data and threshold.

The strong global Q certificates also remain available for subsequent
closed-strip smoothness proofs; they are not discarded after deriving the
boundary conclusion.

## Immutable dependencies and verification

- Direct older supplier: 8d7032bccce47558ddc5b85416777ad322d7ed07,
  `JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceRecovery.lean`,
  SHA256 233a761a353377ab711e88e16339cf1a770fe1ef7fcaeff1779926426c7954c0.
  Its existing seven-root validation remains unchanged.
- Production ReverseTrace: 823065e09d10b0251c770b0f399ce9424fd15f50,
  `JainFirst/Unconditional/StageRegularity/Readout/ReverseTrace.lean`,
  SHA256 06f3150478b5421d06de59aaabf26984bfae8d687bb42fdb518233263c72681f.
- The original canonical recovery and CompletedPhysicalSection interface
  at the same 823 reference are also pinned in PROVENANCE.json.

The new owner is 169 lines and 8,923 bytes, SHA256
8029785720208ec0c47cbbb7da8b90f4f091df2afa01c010fae84a5aed6c57e0.
It has one public theorem, no new structure, no extra geometric assumption
and no new target-trace or inverse premise. The author checked the exact
old regional-body identity and original immutable source hashes without
running Lean. No compiler, workflow, manifest or old proof source was changed.
