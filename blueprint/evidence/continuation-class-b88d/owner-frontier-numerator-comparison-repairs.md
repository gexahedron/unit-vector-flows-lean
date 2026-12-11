# Exact numerator-comparison corrections in pending frontier drafts

The independent growing-frontier review 8ea0fdd2511a34aedc262edf8f669af52a706df9 identified the positive-denominator comparison needed in the existing, uncompiled frontier sources.

OriginalReadyParentCutSeparation changes from 4e9232af4af1bfb51bf017845ec15f7fd3c2ee15 to bc1191ea5c78e960b374a88e2022ba1a1ce0d118.
OriginalFrontierParentReadback changes from 8c06930c7008c54765d0441697584b3f7529b93a to e2acee3e9e4eb06ea87f3a2cecbc89085a611a94.

In each entire file there is exactly one replacement:
    (div_lt_iff₀ hd).1 ...
becomes
    (div_lt_one hd).1 ...

The hypothesis hd is the already derived strict positivity of the original center distance. The normalized sum from hSmall is a quotient strictly less than one. The latter lemma yields numerator < denominator directly; the former yields numerator < 1 * denominator, which does not elaborate to the stated target without simplification.

These are proof-only corrections: no public declaration, hypothesis, conclusion, actual scale/center/forest, import or guard changes. All earlier source reviews remain applicable to the mathematical contracts. Compilation and independent review of this exact delta remain pending. No source is promoted into the active parent24 scope.
