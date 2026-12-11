# I17 owner review: select the original moving clock explicitly

**Candidate:** b25b109585b48eff7990461e6973dde16c3173cc  
**Executed old source:** 49bd2eb5aad2758be5b41b9aeb906c2088f2e352  
**Machine verification:** 032dcc3d8a067f2c94583a139d8817a9223ae31c

This is a minimal proof-only repair of the actual I16 diagnostic in
JainFirst/Unconditional/ContinuationLevelClass/OriginalCylindricalCollaredConservation.lean.
It is source-reviewed and has not yet been compiled.

## Actual failure

The complete packet 595a4515ad6e58552ab83e40ea383b4b9e0cf8ec binds source
5b23f16307ab671038c1b9516e11b19ef475efd6, tree
fe16eb66be9bce1f6a57e895b11678ce2afc7263, run 48868456497,
job 150278105247, attempt 1.

I read the full source and complete failed-owner block at canonical raw
2479–2497 and independently compared that entire block with the local raw.
The raw is 405,622 UTF-8 bytes, SHA256
94b45e581dd6f4953cb472352cf5bce6a52502d8f9a5ab10b581964403e738a3.
The only primary error is source134:5: movingBoundaryClock is ambiguous
between ContinuationData.movingBoundaryClock and
NativeCylindricalSelectedComparison.movingBoundaryClock. The guard/print
errors at158/159 are the reported sorryAx cascade. No strict or audit phase
was reached. Raw2478 separately observes the preceding coefficient theorem
normally Built in41seconds; that observation is not fresh-stage acceptance.

## Exact repair and intended function

Only the existing proof argument at source134 changes:

```lean
(movingBoundaryClock forward)
```

becomes

```lean
(NativeCylindricalSelectedComparison.movingBoundaryClock forward)
```

The following continuity proof remains exactly
continuous_movingBoundaryClock forward. Its defining source is
JainFirst/Pairwise/NativeSelectedContinuationSectionGauge.lean,
blob30bb8c018447c33f6f36fd740cca65f425d3a2ea: the namespace at17 is
NativeCylindricalSelectedComparison, and theorem28–29 states continuity of
that namespace's movingBoundaryClock.

The clock and selected profiles are defined in
JainFirst/Pairwise/NativeCylindricalSelectedComparisonGeometry.lean,
blobe1b3f82a3b3585f94ee2426461fcb57e0479ca19. Its namespace is explicit at29;
the clock definition is50–57, movingProfile60–63 uses it, and movingLowerTrack
66–75 uses that profile. These are the same selected functions already
named in the consumer's Lret and original root-profile arguments. Both
primary blobs were fetched and hashed exactly; builder bound their paths
to the actual executed tree.

The qualification therefore selects the existing intended clock supplied
to the existing collar-transfer theorem. It does not introduce another
clock, map, endpoint identity, payload, class, assumption, or conclusion.

## Preservation and reproducibility

The independent bounded check reconstructs the candidate by its one unique
replacement and reverses it to the entire old file byte-for-byte. Every
byte outside that one expression is unchanged.

The one complete public header at87 is unchanged, SHA256
d8980ad9726ab7f0918d26e5afe492a40044296ed99dad9eaed6155dd3240494.
All imports, section variables, options, guard, axiom print, and remaining
proof text are exact. This module has no private declarations, local
instances or material definitions.

The source changes from8,716 to8,752UTF-8bytes, exactly+36ASCIIbytes.
It retains159physical lines and160split-LF entries. New source SHA256 is
f3bafc841ae4e1d14422b9086256be4aadeda0aed498b47201918be7212de566.
The source and machine blob were fetched back exactly after saving.

The only remaining downstream consumer,
OriginalCylindricalConservationExistence
a52c9c1654f2e16d6045f2054468467fe200bc6b, was read in full for this same
concrete ambiguity. It has zero bare movingBoundaryClock applications.
Its two continuity references are unambiguous, and its moving profiles
are already selected-namespace qualified. No downstream edit is proposed.

No refs, workflow, inventory, scope or action status were changed.
Compilation and the actual fresh contract audit remain pending.
