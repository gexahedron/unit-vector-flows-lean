# Composition finite energy from the original literal splice

Review base: 74df9e63a064544001f77276fa7ed9d31d4d10c4, 10 December 2026.
Retire only continuation-homotopies--composition-finite-energy. Preserve composition-preglue, the actual uniform frames, positive original weight, smooth recovery and physical equation as original inputs or the separately reviewed direct deductions.

## The exact preglue representative

The original action calls U the literal physical preglue, equal to translates on the two windows and spliced in the autonomous middle through a chart centred on the common chord. It names StripGluingPreglue.lean and chartPreglue_boundary as the available construction. We make this already specified constructor explicit in that same Open action:

    U(s,t) = u1(s+tau,t) for s <= -1,
    U(s,t) = u2(s-tau,t) for s >= 1.

Only the compact middle uses the common-chord chart. These are chartPreglue_left/right, not consequences of smoothness or common end limits. A time-dependent chart along the common chord changes the middle expression only. Increase the already available tau0 once before the finite pair b so [-1,1] lies in the autonomous middle; tau0 >= 2 suffices for this inclusion, in addition to the preexisting splice-size requirements. The same lower-track identities read the correct original boundary there. The preglue remains an unsolved Open construction.

## Original longitudinal square integrability

Fix the original composition pair b and an admitted tau. The exact selected K component strips have square-integrable ambient longitudinal derivative by ContinuationFiniteEnergy.continuation_longitudinal_memLp_two_of_original_rates in PreglueComponents.lean. Its hypotheses are the original end-rate and complete-end suppliers and exact collars. It adds no endpoint smoothness or change of weight.

Apply memLp_two_longitudinal_translate and memLp_two_longitudinal_of_exterior in PreglueLp.lean to those two components and the explicit exterior equalities. Smoothness controls the derivative on the compact middle. Thus the longitudinal derivative of the literal preglue, after the fixed original smooth ambient embedding, is in L2. The preglue is not assumed to solve H_tau.

For the original restored frame W_tau, regional zero x_tau and literal map g_tau = W_tau.tube.map x_tau, apply framedSection_physicalLongitudinal_memLp_two in FramedEnergy.lean. It uses delta > 0, the same regional state, physical smoothness and the preceding centre L2 estimate. It derives coordinate smoothness in that very tube and transfers L2 to the same g_tau. It is generic in K and imposes no fixed cut at 0 or 1. We do NOT invoke framedSection_finiteEnergy_of_exactEnds, whose exact-tail hypotheses at 0 and 1 do not apply directly to H_tau.

## Bound the actual H_tau density on its compact image

For the actual H family translatedData, translatedData_sameComplexStructure in NativeRelativeContinuationMovingRelative.lean is literal equality to the complex structure of ofStripData A, for every tau and relative parameter. Thus this actual J is independent of the longitudinal coordinate. Its Hamiltonian and moving lower boundary remain those of H_tau.

The original equation and continuationDensity_eq_tame_square_of_equation give

    density(H_tau,g_tau)(s,t) = omega(v, J_A(t) v),  v = partial_s g_tau(s,t).

The original compactified map has compact image. The smooth ambient embedding supplies a smooth tubular retraction, as already used in FramedEnergy. The existing compact-image two-form bound bounds |omega(v,w)| by a constant times the two ambient tangent norms. Smoothness of continuationSpatialAmbientStructure gives a finite operator-norm bound on {0} x [0,1] x incl(range(g_tau)); exact longitudinal independence transports it to every s. continuationSpatialAmbientStructure_apply_inclusion gives the original tangent identification. Consequently

    |density(H_tau,g_tau) z|
      <= B * || partial_s(incl o g_tau)(z) ||^2

on the original open strip. B may depend on this fixed tau and compact image. No uniform-in-tau estimate is required for finite energy at each original neck.

This is the pointwise argument already used by ConfinedContinuationEnergy.exists_continuationDensity_bound_on_compact, with its bounded-clock case split replaced by the exact original J's longitudinal independence. It requires no new PDE estimate, arbitrary-cutoff extension, norm recentering or auxiliary equation.

Density continuity from the same equation gives measurability. MemLp.integrable_norm_pow gives integrability of the squared longitudinal derivative. Multiply by B and apply Integrable.mono'. This is integrability of the original continuationDensity H_tau g_tau.

Together with the already deduced closed-strip smoothness, both original boundary labels, complete outer chords and original PDE, these are exactly the remaining native strip fields, with the map unchanged. The proof introduces no later threshold and uses no recovered-index or class-addition theorem.

## Limitations and review

End-breaking finite energy stays Open: its correction changes sigma, and the original centre's exterior identities at that actual sigma have not been verified. This review does not infer L2 from endpoint continuity. Finite energy is also distinct from the separate energy-convergence obligation.

The source and exact-contract reviewer supplied the full argument, and a separate proof reviewer checked the fixed-original-J density bound and source/target readouts. This is an inlined mathematical consequence of accepted source theorems and still-required geometric witnesses, not a new Lean build or promotion. Exactly one Open action is removed and none added.
