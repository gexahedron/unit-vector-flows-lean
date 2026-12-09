# Escaped named arguments in the native face assembly

The hosted verification of proof a6fee6e66ff575bc5806bc5a2f221bd3ae9ebfc3, controller 841c14223b97545ea90482fda2fd6912ff950596, run 48266406981, job 148172845356, reached Assembly and rejected two named-argument expressions because local notation X/x reserves those parser tokens. The later unknown-declaration diagnostic was a cascade.

This checkpoint changes only four argument-name spellings in each of Assembly.lean and Consumer.lean: two `(X := X)` become `(«X» := X)` and two `(x := x)` become `(«x» := x)`. The argument names and values are unchanged. Root read back both immutable candidates and verified byte-for-byte equality to precisely these substitutions in the preceding published sources. The independent paper reviewer confirmed the same complete-byte comparison and unchanged public statements, contracts, indexed carriers, typed identity conversion, witnesses, branches and heartbeat settings.

Assembly blob: 9feaec0af2949047bb22bfbc101ab9a12ef51f6b; source SHA-256: 2eb3e81f6163bcef2da8aa6649f0f141749e29ba03e4dfe83bd0e1597a77c09a.

Consumer blob: 1ea133b296234bbd0f884e5efea7327e350e3714; source SHA-256: 057453aa639b35457ce5247c880b591a695a2f1d69325ef8f525f7c471b24ba3.

The preceding run's dependency cache was preserved successfully. Its partial outputs are not full contribution acceptance. The explicit-index proof elaboration still requires the next hosted run; the action remains Open pending all fresh roots, exhaustive actual-origin/recursive-axiom audit and independent evidence acceptance.
