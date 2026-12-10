# Independent delta review: clearing the unit division threshold

This source-only review binds these two exact proof corrections:

* OriginalReadyParentCutSeparation: `4e9232af4af1bfb51bf017845ec15f7fd3c2ee15` → `bc1191ea5c78e960b374a88e2022ba1a1ce0d118`.
* OriginalFrontierParentReadback: `8c06930c7008c54765d0441697584b3f7529b93a` → `e2acee3e9e4eb06ea87f3a2cecbc89085a611a94`.

For each complete file, the final text is exactly the old text after the unique replacement `(div_lt_iff₀ hd).1` → `(div_lt_one hd).1` at its local hNumer argument. No public proposition, map, support, selector, guard, import or other proof byte changed.

The local hypothesis bounds the relevant numerator divided by the positive centre distance strictly below one. The intended conclusion bounds the numerator strictly below that distance. At the project's Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Order/Field/Basic.lean`, blob `f6fd3f68aa48befc3f531140642c8d942bceacce`, `div_lt_one hd` has exactly that equivalence. It avoids relying on definitional reduction of the factor `1*d` produced by the more general lemma.

The original mathematical/source reviews carry forward to these exact final sources. These changes are outside current production scopes and are not a claim of compiler acceptance.
