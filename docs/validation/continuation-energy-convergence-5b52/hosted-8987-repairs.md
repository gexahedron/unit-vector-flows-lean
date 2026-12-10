# Repair after the exact 8987 hosted compiler check

## Authentic result and acceptance boundary

Proof head: `89876191cc249d9ccf82b32ced2661ba8cb52173`.
Scoped run: `48484131668`, attempt 1, job `148938689424`.
Checked integration: `0a36bebee119e7aa3ec299cf72f2d64f82fbcb80`.
Actual checked base: `7dc2df90075fd297673899d85bc28714c3cb6067`.
The older event base remains separately recorded in the original packet.

The authenticated full donor and locked package sources restored successfully.
All twenty implementation modules compiled. Nineteen have clean new Lake build
lines. Consumer has two unused-section-instance warnings, at lines 116 and 147,
and the unchanged warning-as-error policy therefore rejects the build. There
are no hard Lean source errors. The two earlier ambiguous-domain errors and all
four earlier downstream warnings have disappeared.

Audit compiled during that incremental build and emitted 91 required public
types, 18 complete definition bodies, 20 implementation origins and 378
declaration records, with recursive axioms confined to `propext`,
`Classical.choice` and `Quot.sound`. The original full output is preserved in
`hosted-8987/`. These are incremental diagnostics from a failed build. The
mandatory strict fresh-root stage was not reached, and this checkpoint does
not grant compiler or action acceptance.

## Exact source repair

The sole Consumer source change is in the `Families` section variable list:

```lean
-  [FiniteDimensional ℝ X] [ProperSpace X]
+  [ProperSpace X]
```

This is the only occurrence of `FiniteDimensional` in Consumer. It was
automatically included as an unused implicit hypothesis in
`negativeFamilyEnergyConvergence_from_equation` and
`positiveFamilyEnergyConvergence_from_equation`. Both generic predicate types
and their actual emitted bodies already omit that hypothesis. The adapters
only apply the supplied recovery, finite-energy and limit proofs to the same
states; they do not require a new finite-dimensionality premise.

Every other source byte is unchanged. In particular, all definition bodies,
proof bodies and explicit theorem headers are unchanged. The removal does
strengthen the two generic helper theorems by eliminating an unnecessary
automatically included hypothesis; it is not a claim that all elaborated
theorem types remain byte-identical. The `ProperSpace X` instance is retained.
The subsequent Compact, Moving and Paper sections, and the original paper-level
contract, are unaffected. The next compiler must verify the repaired source.

No linter option or warning check is disabled. The producer changes only the
matching Consumer source-pin literal.

| Owned file | Previous SHA256 | Repaired SHA256 |
|---|---|---|
| `JainFirst/Unconditional/ContinuationEnergyConvergence/Consumer.lean` | `6369596ed97e13c57a88ec20a538eb007d56f15ea4a80ffa6ae578f74d1c8534` | `ac9c4aaee60f51d8df40a802eafb7bc5c1325e02f36c126880469a6d5cf0a045` |
| `tools/lean/continuation_energy_convergence_evidence_5b52.py` | `a7662199019ecd6c378ae2c89b92587bb9c1ffcb65c078a6072b0af5dc44e7a4` | `6e64445e094c897ee9206d9dae0923a489647a5f6e42b33f9e21939b0b4741b6` |

The target reviewer authored the one-line removal; root independently verified
the exact whole-file transformation, warning diagnostics and section scope.
The original failed-run packet is independently qualified separately.

## Original mathematical scope

The supplied family, correction states, original positive weight, threshold,
phase, full endpoint paths and boundary tracks remain fixed. Both signs, both
moving directions and all nine original paper constructors remain covered.
No energy limit or replacement recovery map is added as an assumption.

All 21 fresh roots, 91 required public heads, 18 full definition bodies, and
actual-origin/private/generated recursive standard-three-axiom checks remain
mandatory. Audit, the manifest, scoped workflow, compiler/configuration and
common build gates are unchanged. The original action remains Open with its
unchanged statement, assumptions and five prerequisites. No blueprint, layout,
manuscript or peer source is changed by this repair.
