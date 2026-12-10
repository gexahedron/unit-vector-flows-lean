# Residual-aware covariance: working research checkpoint

Status: **UNCOMPILED / implementation in progress / independent source review pending.**

This checkpoint saves the analytic core of one bounded package for action continuation-maps--breaking-sliced-inverse. It is not a completed preglue/component covariance theorem and is not a production contribution.

TubeHamiltonianResidualCovariance.lean extends the existing production Hamiltonian tube-family calculus. Its first theorem retains the derivative of the same Gram reader applied to the actual ambient residual. Its second theorem compares two actual local physical and variation germs with injective vertical derivatives of the same range, retaining both reader terms. Neither theorem assumes the residual vanishes.

The two readers in this analytic core use the same fixed Euclidean identifications, exactly as required by the production smoothLeftInverse_eq_of_range_eq theorem. The original ordinary spatial Gram reader may use a different ambient identification. No equality of those different ambient extensions is asserted.

## Remaining implementation in this same package

The concrete adapter must derive the physical and variation germs from the original recovered coordinate Q and actual retained preglue frame, identify the full literal coefficient derivatives on original-radius fibre neighbourhoods, and retain the original Hamiltonian/height identity hH. That work is still in progress. The generic derivative certificates, range equality and geometric germs are ordinary analytic inputs here; they have not yet been discharged for the concrete splice by this checkpoint.

The full covariance error must retain the actual nonzero residual. No whole coefficient difference, zero residual on the splice, global trace result, phase control, weighted translation isometry, or completed right inverse is assumed or claimed.

## Provenance

The implementation follows the production proof in JainFirst/Unconditional/StageGluing/BaseCorrection/Onto/Residual.lean at immutable source 2a7ff96c61da7a23836c93b6dba507154f5fedbf. Its public bytes were independently checked: SHA256 ff3111fac32aac6ac88e0448d1a2613dc851ad816a147f486a65674e59da9b02, Git blob 6f8b56437ceab99dffd3a8b8af49615d246f1212.

Candidate source SHA256: 242ad38d8819bd08b29f512d6d323e5a7f30173b1161f6da01d3034f7b63aae1.

No Lean/Lake/compiler was launched. No production file, controller, workflow or contribution manifest is changed. Hosted residual-run monitoring remains a separate validation task.


## Second working checkpoint: literal coefficient germs

Two supporting modules now derive the physical-tube readback on the whole
original fibre ball and identify the actual raw-jet derivatives with the
literal preglue and original ordinary four-term coefficients. The ordinary
bridge reuses production completedSection_coefficients_eq_pair directly.
The preglue bridge uses the original continuation datum at a literal
ExactOnStripData plateau; its equation is not assumed.

The original Hamiltonian equality with mixedStageRoundData remains explicit.
Translations are only affine maps of the source. No source completion,
weighted translation isometry, enlarged overlap, or replacement tube is
introduced.

The concrete local source-germ covariance adapter and uniform bound for its
combined two-reader correction are still being assembled. This checkpoint
does not claim those unfinished conclusions. Every source remains
UNCOMPILED, and independent review is pending.


## Third working checkpoint: actual local full covariance

NativeContinuationPreglueOrdinaryResidualCovariance now derives the full
literal coefficient identity at the unchanged recovered coordinate field.
Its physical-map premise is only the local source germ already returned by
splice recovery. Local smoothness of both actual finite frame fields,
the two ambient variation identities, equal vertical ranges and the
arbitrary raw-jet formula are proved from the original data.

The exact identity retains both fibre-reader derivatives:
pre symbol = M(ordinary symbol on jet(N)) + pre correction
             - M(ordinary correction on N applied to the value slot).

This is not yet the final frozen package. The compact bound for the combined
reader correction and its production exponential-decay attachment are still
in progress. Every file is UNCOMPILED and independent review is pending.
