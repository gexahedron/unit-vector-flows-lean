# Repairs after the f440 compiler check

This checkpoint follows proof head `f44082ceb185f586ce095a473e86e3592de7e14f`
and scoped run [48457489148, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48457489148).
The actual checked merge was `e2fa15e8153fe7c03e829b9e2c42cbede9cea072`,
with parents `57f24704ded209067fedc2274e8fd002353759b1` and the proof head.
The event's older base `a288d3696904c763b280d842895a7d1d955650ad` is recorded
separately. The check failed. The repairs below still require compilation.

## Actual compiler result

The eighteen preceding diagnostics were reduced to four: two distance/norm
conversions in CoefficientCompact and two redundant simplification calls in
PreglueEnergy. There were no Lean warning headers. Eleven owned implementation
modules built cleanly in Lake: CompactImage, Curvature, DensityComparison,
EnergyQuadratic, FamilyContract, NeckLimit, Preglue, Readout, SpliceIntegral,
VelocityL2 and WeightedL2. These are the same eleven as the preceding run.

The seven downstream implementation modules were blocked. No strict fresh-root
check or exhaustive Audit result was produced. The required inventory remains
twenty implementation roots plus Audit, ninety-one public heads and eighteen
complete definition-body dumps. Those counts describe the acceptance scope,
not successful outputs from this failed run.

## Narrow source repairs

| File | Previous SHA256 | Repaired SHA256 |
|---|---|---|
| CoefficientCompact.lean | `fa44a2cdc2286db4499222c2ed8e1cf1692cad86cbece1160f44737d72d7b0e3` | `8a0d9fea4786d77296a75dded04bcf8dc80099162ce8c6f5a524252ef608a92d` |
| PreglueEnergy.lean | `c559304e6b5734441c65be56ca2303b58229647b89f604d76b26e2c912cbbb10` | `105b2ae271f97c85506e5df05e6a6c06d7a32c68afc7265fbb2d41af32d3f695` |

CoefficientCompact now applies the existing product-distance and norm-distance
equalities with explicit points. The first equality identifies the distance
between two points with the same bounded clock coordinate with the original
physical displacement norm. The second converts the coefficient distance
estimate to the required coefficient norm estimate. The existing bounded-clock
identity then gives the result at the original source point. This changes no
metric instance, norm, modulus, theorem statement or hypothesis.

PreglueEnergy removes only `dsimp` from the two atTop translation branches
where the compiler reported that it made no progress. Both retain the existing
`ext R` and `ring` steps. The two atBot branches that already elaborated are
unchanged. All eight public/private theorem headers remain byte-identical.

The authors, root and independent cross-reviewers compared the complete diffs
with the authentic diagnostics and locked Mathlib APIs. All three declaration
headers in CoefficientCompact are unchanged. No admission, added assumption,
linter suppression or gate relaxation is introduced. This is source review;
the repaired successor has no compiler acceptance yet.

The producer helper changes only these two source hashes. Its SHA256 is
`a52be0be033b195a2531caeec329ec6b31c8210616fa40513edd041855ff4958`.
All twenty-eight pinned files match the local source. Its executable logic,
the scoped workflow, shared build controls, contribution manifest, compiler
configuration and exhaustive Audit are unchanged.

## Complete original failed evidence

The complete original provider ZIP, inner archive, checksum and manifest are
preserved under `hosted-f440/`, alongside the full provider journal, provider
records and the explicit failure receipt. The original ZIP is 82,655 bytes,
SHA256 `91a41fc318ac418515454893e18d8864603814cfa2963ca33948d9b1d9f0a5dc`.
The inner tar is 72,222 bytes,
SHA256 `bcb5357dfc91b0c8116223dd748cc7a6911717ec124d054d5cf2608ca3f5d667`.
It contains thirty-four payload files and one manifest, all regular members.

The full journal is 157,393 UTF-8 bytes,
SHA256 `555fd949a6ec3841784a40dc6bd1a4375ef0913fa487c81d70c1663453058679`.
The receipt SHA256 is
`239885f559c0316e8801f05e756ed6fa5bb4db17e9e718395b49e3af852ca6b8`.
Readable projections include the incremental log, plan, summary and donor
receipt. All captured source/control bodies remain in the original archives.

Independent review matched the provider artifact digest, both archive layers,
the exact bounded inventory, every payload hash, all thirty captured
source/control files to both the frozen proof head and checked merge, and the
complete journal to a fresh provider retrieval. The receipt records failure,
the actual four diagnostics and the absence of strict/Audit acceptance.

The pinned full donor restored successfully after an owned-cache miss. The
runner then saved 3,074,027,358 bytes of incremental progress before completing.
The cause of the owned-cache miss remains unestablished. Neither restored nor
saved cache progress replaces the fresh owned-root checks.

## Original contract and coordination

The same selected family, correction states, weight, phase, full endpoints,
boundary tracks and real neck tail are retained. The original action remains
Open with its original statement, assumptions and five prerequisites. No
blueprint record, frozen position or manuscript text is changed.

The physical-equation and coherent-corrections supplier handoffs remain the
source-compatible interfaces recorded in `hosted-cee-repairs.md`. Their source
heads were unchanged at this checkpoint. The current main advance added only
separate peer files and changed no existing dependency, control or paper file.
No compiled combined adapter or acceptance of those peer packets is claimed.
