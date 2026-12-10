# Independent compiler-delta review: finite radial successor index

Source: OriginalProbeRadialClassification.lean.
Before: 588a76af278ce54c50681b5bcedf52037649155f.
After: 1ca9e6cc4e60c722c9736ad0e6225fa9a9475403.

I fetched both exact blobs and mechanically verified that the complete
new source is the old source with exactly one replacement:

After apply Fin.ext in hSucc, dsimp only [j] becomes
change k - 1 + 1 = k. The following omega is unchanged.

This is the actual natural-number equality underlying the Fin equality.
The local j is the Fin constructor with value k-1; Fin.succ adds one,
and the right-hand Fin constructor has value k. The existing hkPos
proves 0<k, so natural subtraction cancellation is valid. The edit
exposes the definitional value equality to omega; it adds no assumption,
branch, selector or mathematical conclusion.

Both public statements, all other proof code, imports, options and guards
are byte-identical. The delta is consistent with the reported live
compiler failure caused by the opaque coercion of the Fin successor.
The source-level repair passes independent review.

This note binds the exact source delta and reported live diagnosis.
It does not claim that the repaired source has compiled. A complete raw
run-log binding and strict rerun acceptance remain separate evidence.
