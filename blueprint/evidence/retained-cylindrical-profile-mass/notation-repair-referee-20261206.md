# Independent notation-repair addendum — 6 December 2026

**Verdict: SOURCE REVIEW PASS. Fresh compiler acceptance remains pending.**

This addendum supplements the original profile-mass and selected-profile reviews. It preserves their mathematical analysis while recording an actual elaboration failure, the exact source repair, and revised source bindings. The original source reports are unchanged. This review does not promote a blueprint node or declare a successful Lean run.

## Observed failure

GitHub run `47657528448`, helper head `72b7d00ef65495d81e200e9f700863ed8e1f9815`, reached `JainFirst.Pairwise.NativeCylindricalProfileMass` and failed its strict compilation. The original core source SHA256 was `4dbec93747abd7281e5dcad0355dc9804afe969e7890830a92db22aa0454fab2`.

The provider-bound artifact is `15991839547`, archive SHA256 `858d46b4f1053616b05c6a31560184c37cc428db717e8eb86dab5678887d7c30`. I independently verified that digest and inspected the actual receipt and log. The receipt records exit code 1, 19.482 seconds, stable before/after inputs, `warningAsError=true`, the explicit 10000 MiB cap, and no output artifacts. Its SHA256 is `ffbd89882db44714492bbcffce1afa7e8c947dee391a61993b0d8903ea98da84`; the log SHA256 is `6b64a11bed52097f91ba831ef78a4e3dbc44d1745186c604a35bf4e75063db6b`.

All 72 error lines are `lean.unknownIdentifier` diagnostics in the two section-level selection-variable commands. The inaccessible identifiers are precisely those introduced by the `RD`, `P`, `WB`, and `A` local notation expansions. The original core therefore did not compile. There is no successful old elaborated declaration to compare against; the equivalence claim below concerns its exact intended source type, verified by expansion.

## Exact repair

The combined patch SHA256 is `882faad971b52258ab7ee958241551b83b6a78077830bacf2db8b716dbea18ce`.

Only four section-level selection binder types change: outgoing and incoming in the core module, and the same two binders in its unconditional wrapper. The wrapper had the identical abbreviation pattern and had not yet been reached by the failed run. Its repair is proactive; this addendum does not claim an observed wrapper compiler failure.

Each repaired type remains `MixedStageCobordismRelativeUniformFamilySelection` with exactly the same arguments:

- `RemainingDart edge`;
- the lower embedding at `originalHeightData hRef upper hUpper a (∅, false)`;
- the upper embedding at the same `edge`, `hR`, and `s`;
- the range certificates of those same embeddings;
- the literal datum `retainedData hQ W p s b`;
- the original real parameters `r` and `η`.

The outgoing profile remains `contDiff_cylindricalTestProfile` at the buffered window's height and centre `C + 1`; the incoming profile retains the same height and centre `-C - 2`. The replacement spells the projections `NativeCylindricalTestWindow.H` and `.C` explicitly. No datum, height, end tuple, stage, Hilbert parameter, section selection, or binder order changes.

I checked each repaired binder against an independently written expansion of the original local notation. Removing those four binder spans leaves the before/after files byte-identical. In particular, every theorem declaration and proof body outside the expanded contextual types is unchanged: the incoming `edge ∉ s` restriction, arbitrary original full-index-two fixed-ended sequences, strict original subsequence, actual retained profile chain, `2π` budget, and same-chain index contradiction are preserved. No additional premise, omitted witness, replacement selection, axiom, or proof bypass is introduced.

The weight consumers, selected-member assembly, and both exhaustive audit sources are byte-identical to their prior reviewed versions. The audit requirements remain four actual implementation origins and seventeen public heads, with every private/generated declaration examined and only the standard three recursive axioms allowed. Their successful execution is still required.

## Source bindings

| Source | Previous SHA256 | Repaired SHA256 |
|---|---|---|
| `NativeCylindricalProfileMass.lean` | `4dbec93747abd7281e5dcad0355dc9804afe969e7890830a92db22aa0454fab2` | `d49a1d9da0478685088fe566a6c19d0faf2a18dfdaa234369ee1330d3695c530` |
| `NativeCylindricalProfileMassUnconditional.lean` | `69e19c07a9dcfe4638e1060294f04a4271f2a8100921ad4a6b8304292a82bb8e` | `20636c1f7e75a4bf751de07bacbc92bd49149438c8a4ee4ce1384c28968b8ddb` |

The original six-source mapping is preserved byte-for-byte as `profile-mass-referee-all-sources-before-notation-repair-95de8263.json`, SHA256 `f0a9b7e29dbaeef3a2c1d67f3d83ce4896589f07f533c7389c7aab68f7c87ec0`. It remains the historical mapping for proof commit `95de826322871c2fa10272926c538494e316ab72` and the failed runs built from that commit.

The active `profile-mass-referee-all-sources.json` and the versioned `profile-mass-referee-all-sources-after-notation-repair-20261206.json` contain all six current hashes. Their SHA256 is `5ff04d5718cb153812c9f4e64c9e718c087db23551fb12f25a1a12059b46e017`. The other four values are unchanged. The accompanying machine-readable review is `profile-mass-notation-repair-referee-20261206.json`.

## Acceptance still required

The next candidate must pin a new immutable source commit containing these exact repaired bytes, recompute the source-replay obligations, and freshly compile all six owned roots under the unchanged strict recipe. Both actual audit transcripts and all thirty-six owned output parts must pass the independent artifact acceptor. The failed run supplies useful inherited dependency receipts and diagnostic evidence; it supplies no accepted owned proof artifact.
