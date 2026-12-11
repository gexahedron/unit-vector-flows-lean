# Independent root db1 visibility repair

PASS for the exact source delta and unchanged proof contract; compiler rerun remains pending.

OriginalMixedRootProbeRegimes old593e9af49aa99bdee71e0e17629a00687071a662 → new2e9597d83183f57935002474554a3389bdc346b2. Full-file reverse comparison is exact after removing the sole added line `import all JainFirst.StripCompactnessRescaling`. Every declaration header, proof body, axiom guard, name, kind and option is unchanged.

Complete diagnostic packeta4dc6b518ce96d2c9a6fe3dfa63e6b57c4f1fd99 binds source db1ca296595bd2af12a8224689708bd978a58175, run48677076441/job149617841720, raw SHA256f5253198e99eb689dc40afd189cef9d967e9298cb187798da90e78ad7758fdbc. The sole primary failure is line368: the target `(probe ∘ refineProbe) n ∈ complexStrip` could not be reduced by change to its imaginary-coordinate Icc predicate. The physical-strip input conversion was accepted.

I fetched the defining source dfd6851cd58e4d64f0ccae27285e4973021fe3fe and checked its actual declaration `def complexStrip : Set ℂ := {z | z.im ∈ Icc (0 : ℝ) 1}`, in a public section without expose. A direct import-all makes that same definition available to the existing change command, as already used by the reviewed boundary-fill sources. This exposes no new theorem assumption and changes no mathematical set or source domain.

Old source SHA256 d1c18a3943eabffc1667db9408f9634ab1da6324e295c2b21e2ed06170e06664.
New source SHA256 3f12937f3d746d43b2445a56eb6e9a85ef98a3ff5dc218831154910a039a30e7.

This is a source-bound visibility repair only. The failed run had no fresh phase, and this review does not replace the unchanged hosted compiler/audit gates.
