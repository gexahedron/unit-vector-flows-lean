# Cylindrical directional repair after run 48714277599

This is an uncompiled, two-line repair of the exact proof `7271c1d17b0f91810d5ff93eed3e5f8b83171700`. The original required-root gate failed and supplied no fresh audit acceptance.

The first change uses the current global `zero_apply` lemma in place of its deprecated continuous-linear-map alias. The second explicitly instantiates the existing core-model theorem with `(V := E)`, preserving the original model space, norm and all subsequent arguments. The compiler had inferred the tangent-space spelling from the first argument and could not synthesize its normed-group instance. Mathlib intentionally keeps that type from reducing during typeclass inference even though its defining carrier is the original model space.

Both public theorem headers, all imports/options, every original geometric input, the weight and the all-slope conclusions remain unchanged. Reversing exactly the two recorded substitutions recovers every original byte. The other two implementation owners, audit, manifest, parser and controls remain unchanged. No norm instance, spectral cap or desired inverse premise is added.

`original-incremental.log` is the exact index-bound original diagnostic. The full job log and archives remain internal. `SOURCE-DIFF.patch` and `PROVENANCE.json` bind the complete delta and primary API evidence. Native execution was unavailable; successful recompilation is pending a separately reviewed hosted retry.
