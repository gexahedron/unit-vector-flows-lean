# Retained-target first compiler failure: selected original contexts

These two short contexts are copied exactly from the completed original job for run `48742857889/1`, job `149839117476`. Only GitHub timestamp prefixes were removed. The entire original incremental record remains internal and was recovered as one contiguous range matching its indexed 7,227 bytes and SHA256 `03dd0ca1b582b1140805439b8711f9f8b0a5d20433c4cedc48814c1aa5ff0753`.

The sole failed owner is `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction` at exact proof `a1c21b19ed535c90d3275627feb5b8dc00f8a412`. Its unchanged source is 5,408 bytes / SHA256 `572584f7fecd2f0d321361afeb22af7a994ab7adfceee51f2bd781284a2735be`. The first context is an exported-definition exposure error; the second contains two deprecated-name warnings, which are fatal under the original `--wfail` build.

## Exported region equality

Original full-job lines 960–965; 408 bytes; SHA256 `4a2ec6025bd8ee9caed567089387fffa111318795417d01ba5f1d9a70d9c3aac`.

```text
error: JainFirst/Floer/V4/PairExistence/SpatialStripTubeRadiusRestriction.lean:60:0: Not a definitional equality: the left-hand side
  (T.withSmallerRadius r hr hrT).region
is not definitionally equal to the right-hand side
  {b | ‖T.value b‖ < r}

Note: This theorem is exported from the current module. This requires that all definitions that need to be unfolded to prove this theorem must be exposed.
```

## Two deprecated aliases under --wfail

Original full-job lines 966–973; 467 bytes; SHA256 `9bc6e4d692f47b9df6de6cfd3757af7ae1bb6eac78a25a9c1fac86d57e130d6c`.

```text
warning: JainFirst/Floer/V4/PairExistence/SpatialStripTubeRadiusRestriction.lean:87:6: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
warning: JainFirst/Floer/V4/PairExistence/SpatialStripTubeRadiusRestriction.lean:87:18: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
```

No original full log, complete index, archive, inherited inventory, audit payload or checker output is included. The failed source receives no fresh or mathematical acceptance. The approved receipt checker was not invoked. The full action remains Open.
