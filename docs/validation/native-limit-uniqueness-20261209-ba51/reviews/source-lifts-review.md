# Independent review: native source-lift consumer bridge

Reviewer: /root/paper_audit. These are sibling/parent-authored sources; the reviewer authored DiscSourceTranslation and DiscNativeLifts, whose correctness is not independently certified by this report. Source review only: exact compilation and recursive-axiom validation remain separate.

## Exact reviewed sources

- `SourceTranslationCore.lean`: SHA256 `fb7b63b4e41e6c8276b7c3583008f9c9b161831d56dfb897f59157dae27a2619`.
- `SourceTranslations.lean`: SHA256 `dd793a3e34fe29f002a407303f053dcaccdcf53be03557229aefcf710289736f`.
- `StripNative.lean`: SHA256 `22dcdf3a5aa453c15a87419402b10dc9e6d95d6d62ed5859688e6aba8440b5d1`.
- `StripNativeLifts.lean`: SHA256 `b82d0b9471eab059199e52b8c48d68705a7cbeeb5c0b27ba8f920c341e51a2e8`.
- `MixedNativeLifts.lean`: SHA256 `32f521223aa76a6bea1287734229cbac91150f53d9a047dcf1370d3c70b5ab6c`.

## Finding

No substantive mathematical gap was found in the reviewed source-lift bridge. It closes the distinction between a theorem about one original configuration sequence and the actual quotient-level convergence relation, which permits two different native lifts of the same original moduli sequence.

## Actual source translations

`exists_source_shifts_of_moduliPoint_eq` applies the actual unary configuration/moduli homeomorphism to pointwise moduli equality. Equality in the original strip translation quotient yields a real translation at each index, and compactified-map extensionality makes that relation literal map equality. The complete pair data and full input/output chords are unchanged. The resulting translation sequence is allowed to be unbounded; this is appropriate, because it is a source-gauge relation, not an asymptotic comparison hypothesis.

`source_translation_compact_values` adds exactly this translation to each supplied profile centre. This is a pointwise identity of the source-reading functions, so neither a new limit nor a new target representative is assumed. The actual Hamiltonian energy is translation-invariant. In `stripBrokenConverges_source_translation`, both component centres acquire the same source translation, while the separation parameter and the order of the two supplied component representatives are preserved.

## Strip U1–U3 across different lifts

The second native reading is transported onto the first actual physical source sequence. U1 then compares the same target representatives with the first reading’s original complete energy identity. U2 transports the entire supplied second broken reading, including its exact energy identity, before applying the already reviewed physical contradiction. U3 transports the second broken reading and preserves the complete intermediate chord and ordered target components. The final identifications use the original unary moduli homeomorphism, so they are equalities of the actual native targets. No source-invariance theorem for arbitrary FullBuilding convergence is assumed.

## Mixed cases across different lifts

The mixed proofs obtain input=output from the actual stationary-bubble face, then keep the first lift’s nonstationary strip reading unchanged. The second lift’s supplied disc reading is transported to the first sequence using the exact pointwise source translations. Positive mass in the first profile’s interior window contradicts exhaustion outside the transported disc core. The outer broken profile is used at the published centre c−σ with its actual original nonstationarity proof. The side, limiting disc and scale of the transported reading are unchanged by its constructor; its node increases by the source translation. That constructor is reviewer-authored and requires independent review elsewhere.

## Remaining acceptance boundary

These sources establish the correct physical strategy for the lift mismatch. The consumer assembly must still unpack both actual nativeConv witnesses, derive pointwise equality of their moduli points through the same quotient sequence, preserve the original full RelativeClassB parameter, and invoke the appropriate one of the six cases. Source review does not assert those later consumer declarations are compiled or accepted.

## Module-boundary refresh

The six physical source-translation helpers were moved to SourceTranslationCore.lean with their mathematical statements and proof bodies unchanged. SourceTranslations.lean publicly imports that core and retains the native quotient-to-translation theorem. All reviewed uses retain their existing signatures and proof direction. This is a dependency-boundary split, not a change to the original source objects, hypotheses, conclusion, or witness transport. Compilation of the split imports remains a separate gate.

## Section-hypothesis and beta-reduction refresh

Reviewed the final Core `include hmap` and the explicit `change` that exposes the two stripMap expressions in the compact-value congruence goal. The former retains the intended supplied pointwise source-translation premise in the declarations; the latter is only definitional beta-reduction before the original identity rewrite. Neither changes the physical target, reading centres, energy, separation or order. The current Core SHA256 is fb7b63b4e41e6c8276b7c3583008f9c9b161831d56dfb897f59157dae27a2619; its exact receipt independently inspected here reports exit 0, stable inputs and warningAsError true.

Reviewed the same-u StripNative and two-lift StripNativeLifts `include` lines. They retain the already-intended chart/mass/data/distinct-label and, for the lifted statement, domain/closed-label/pointwise-quotient premises used by the original proof. The actual proof bodies and intended argument order remain unchanged. No new premise is added to the closed concrete family contracts. Native source compilation and full-origin acceptance still remain separate.

## Native dictionary dependency reduction

Reviewed SourceTranslations’ replacement of the broad NativeStripConvergence.Main import by the accepted UnaryStripRealizationGeometry and the specific exposed dictionary definitions. The hQ proof now states directly the same original unary homeomorphism applied to each actual moduliPoint and uses congrArg of hpoint.symm. This is the definitional identity previously supplied by the named Main lemma; the native theorem’s full statement, supplied source lifts, output translation direction and subsequent Quotient.exact/map extension are unchanged. No new reader or representative is selected.

The exact current SourceTranslations source SHA256 is `dd793a3e34fe29f002a407303f053dcaccdcf53be03557229aefcf710289736f`; its inspected receipt reports strict exit 0 with stable inputs and warningAsError true. This is a genuine kernel-checked native moduli-to-physical-source bridge. It does not by itself certify the remaining native disc adapters, full consumer or exhaustive final audit.

## Native lift telescope notation repair

Independently reviewed StripNativeLifts SHA256 `f01c15c7057d131c80ffd28a7e3d51cda710b2115b60ce551ca0d50f4e8070b8` against the previous source and the actual hosted diagnostics. The variable telescope now writes `D.Configurations ![a,b] (unaryInputs D a b input) output` directly for both original configuration sequences, and spells the same `moduliPoint D ![a,b] (unaryInputs D a b input) output` twice in their equality premise. The deleted local `U` notation was only an abbreviation for exactly this carrier; `X` and `x` abbreviations expand to the same expressions. Thus source and target endpoints, configuration sequences, original pointwise quotient equality, theorem parameters, and all proof bodies are unchanged. This corrects captured inaccessible local identifiers reported by the compiler at the declaration of `u`, `u'`, and `hpoint`; it introduces no premise or selection. No mathematical gap found. Strict native re-elaboration remains required.
