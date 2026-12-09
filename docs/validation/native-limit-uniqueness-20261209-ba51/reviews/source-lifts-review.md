# Independent review: native source-lift consumer bridge

Reviewer: /root/paper_audit. These are sibling/parent-authored sources; the reviewer authored DiscSourceTranslation and DiscNativeLifts, whose correctness is not independently certified by this report. Source review only: exact compilation and recursive-axiom validation remain separate.

## Exact reviewed sources

- `SourceTranslations.lean`: SHA256 `fdcf1a49c5d776e4522c7b1eaeb27230253e40d0b05b24f75a599676e848cc65`.
- `StripNativeLifts.lean`: SHA256 `8b1518a7d8b914fcc2b32b42a793f545efd194ae3d73f911c84af5c7cbd729ff`.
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
