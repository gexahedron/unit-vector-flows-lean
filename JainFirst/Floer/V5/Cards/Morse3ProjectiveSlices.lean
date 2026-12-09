module

public import JainFirst.Floer.V5.Cards.Morse3Projective
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.EuclideanMetric
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Metric
import all JainFirst.Floer.V5.Cards.Morse3Projective
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Minimum slices for the explicit RP³ function without transversality

Its critical values equal the indices. Hence a nonconstant trajectory leaving index
one can only end at the coordinate minimum. The one-dimensional unstable manifold
then gives exactly two points on the middle level for every adapted field. This
discharges the Morse--Smale premise of this particular slice count; it does not prove
the Morse--Smale condition at the two intermediate critical points.
-/

public noncomputable section

open Bundle Function Projectivization Set TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.Floer.V5.Morse3

/-- The explicit RP³ Morse function takes its index as value at each critical point. -/
theorem rp3_critical_value_eq_index (p : ℙ ℝ (Fin 4 → ℝ))
    (hp : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function p = 0) :
    rp3Function p = (manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function p : ℝ) := by
  have hc := mem_criticalPoints_iff_mfderiv_eq_zero.2 hp
  rw [rp3_criticalPoints] at hc
  obtain ⟨k, rfl⟩ := hc
  rw [rp3_index]
  exact projectiveMomentFunction_mk_single (𝕜 := ℝ) _ _

/-- Every nonconstant trajectory out of index one ends at the coordinate minimum,
for every adapted field of the explicit function on RP³. -/
theorem rp3_mem_stableSet_minimum
    {A : (p : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p}
    (hA : IsAdaptedPseudoGradient rp3Function A) {q y : ℙ ℝ (Fin 4 → ℝ)}
    (hq : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function q = 0)
    (hi : manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function q = 1)
    (hy : y ∈ hA.flow.unstableSet q) (hyq : y ≠ q) :
    y ∈ hA.flow.stableSet (coordinateLine 0) := by
  obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 ((hA.iUnion_stableSet rp3_isMorse).symm ▸ mem_univ y :
    y ∈ ⋃ x ∈ {x | mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function x = 0}, hA.flow.stableSet x)
  have hqm : q ≠ m := by
    rintro rfl
    exact hyq (hA.eq_of_mem_unstableSet_inter_stableSet ⟨hy, hym⟩)
  have hv := hA.mem_Ioo_of_mem_unstableSet_inter_stableSet hqm ⟨hy, hym⟩
  have hvq : rp3Function q = 1 := by rw [rp3_critical_value_eq_index q hq, hi]; norm_num
  have hvm := rp3_critical_value_eq_index m hm
  have hm0 : manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function m = 0 := by
    have hlt : (manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function m : ℝ) < 1 := by
      linarith [hv.1, hv.2]
    exact Nat.lt_one_iff.1 (by exact_mod_cast hlt)
  rwa [rp3_unique_index_zero m hm hm0] at hym

/-- Every adapted field for the explicit RP³ function has exactly two trajectories
from an index-one critical point to the unique minimum. No Morse--Smale premise is needed. -/
theorem rp3_two_trajectories
    {A : (p : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p}
    (hA : IsAdaptedPseudoGradient rp3Function A) {q : ℙ ℝ (Fin 4 → ℝ)}
    (hq : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function q = 0)
    (hi : manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function q = 1) :
    (hA.morseTrajectorySlice q (coordinateLine 0)).ncard = 2 := by
  let hN := hA.neg rp3_isMorse
  have hqn : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) (-rp3Function) q = 0 :=
    mfderiv_neg_eq_zero_iff.2 hq
  have hin : manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) (-rp3Function) q + 1 =
      Module.finrank ℝ (Fin 3 → ℝ) := by
    have := (rp3_isMorse.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hq
      ).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    omega
  have hu (x : ℙ ℝ (Fin 4 → ℝ)) : hA.flow.unstableSet x = hN.flow.stableSet x :=
    hA.unstableSet_eq_stableSet_neg rp3_isMorse x
  have hs (x : ℙ ℝ (Fin 4 → ℝ)) : hA.flow.stableSet x = hN.flow.unstableSet x :=
    hA.stableSet_eq_unstableSet_neg rp3_isMorse x
  have hW (y : ℙ ℝ (Fin 4 → ℝ)) (hy : y ∈ hN.flow.stableSet q) (hyq : y ≠ q) :
      y ∈ hN.flow.unstableSet (coordinateLine 0) := by
    rw [← hu] at hy
    rw [← hs]
    exact rp3_mem_stableSet_minimum hA hq hi hy hyq
  have hvq : rp3Function q = 1 := by rw [rp3_critical_value_eq_index q hq, hi]; norm_num
  have hv0 : rp3Function (coordinateLine 0) = 0 := by
    rw [rp3Function, coordinateLine, projectiveMomentFunction_mk_single]
    norm_num
  have heq : hA.morseTrajectorySlice q (coordinateLine 0) =
      hN.flow.unstableSet (coordinateLine 0) ∩ hN.flow.stableSet q ∩
        {z | (-rp3Function) z = -((rp3Function q + rp3Function (coordinateLine 0)) / 2)} := by
    ext z
    simp only [IsAdaptedPseudoGradient.mem_morseTrajectorySlice, mem_inter_iff, mem_ofPred_eq,
      hu, hs, Pi.neg_apply, neg_inj]
    tauto
  rw [heq]
  exact hN.ncard_unstableSet_inter_stableSet_inter_level_eq_two hqn hin hW
    (by simp only [Pi.neg_apply, hvq, hv0]; norm_num)
    (by simp only [Pi.neg_apply, hvq, hv0]; norm_num)

/-- The two RP³ minimum-slice points are paired by a fixed-point-free involution,
without a Morse--Smale hypothesis. -/
theorem rp3_minimum_slice_pairing
    {A : (p : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p}
    (hA : IsAdaptedPseudoGradient rp3Function A) {q : ℙ ℝ (Fin 4 → ℝ)}
    (hq : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function q = 0)
    (hi : manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function q = 1) :
    ∃ σ : hA.morseTrajectorySlice q (coordinateLine 0) →
        hA.morseTrajectorySlice q (coordinateLine 0),
      Involutive σ ∧ ∀ u, σ u ≠ u := by
  classical
  have hc : Nat.card (hA.morseTrajectorySlice q (coordinateLine 0)) = 2 := by
    rw [Nat.card_coe_set_eq]
    exact rp3_two_trajectories hA hq hi
  let : Finite (hA.morseTrajectorySlice q (coordinateLine 0)) :=
    Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite (hA.morseTrajectorySlice q (coordinateLine 0))
  let e : hA.morseTrajectorySlice q (coordinateLine 0) ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hc)
  refine ⟨fun u ↦ e.symm (e u).rev, fun u ↦ by simp, fun u hu ↦ ?_⟩
  have he : (e u).rev = e u := by simpa using congrArg e hu
  have hv := congrArg Fin.val he
  simp only [Fin.val_rev] at hv
  omega

/-- The explicit RP³ function has a smooth negative-gradient metric and an adapted
field with unconditional minimum-slice pairings. Morse--Smale transversality is not asserted. -/
theorem exists_rp3_metric_minimum_slices :
    ∃ (b : ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
        (fun p : ℙ ℝ (Fin 4 → ℝ) ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p))
      (A : (p : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p),
      (∀ p z, b.inner p (A p) z = -(mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function p z)) ∧
      ∃ hA : IsAdaptedPseudoGradient rp3Function A,
        ∀ q : ℙ ℝ (Fin 4 → ℝ), mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function q = 0 →
          manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) rp3Function q = 1 →
          ∃ σ : hA.morseTrajectorySlice q (coordinateLine 0) →
              hA.morseTrajectorySlice q (coordinateLine 0),
            Involutive σ ∧ ∀ u, σ u ≠ u := by
  obtain ⟨b, hA⟩ :=
    rp3_isMorse.exists_contMDiffRiemannianMetric_isAdaptedPseudoGradient_neg_mgradient
  let : Bundle.RiemannianBundle (fun p : ℙ ℝ (Fin 4 → ℝ) ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :=
    ⟨b.toRiemannianMetric⟩
  refine ⟨b, fun p ↦ -Manifold.mgradient 𝓘(ℝ, Fin 3 → ℝ) rp3Function p,
    ?_, hA, fun q hq hi ↦ rp3_minimum_slice_pairing hA hq hi⟩
  intro p z
  rw [← b.inner_eq, inner_neg_left, Manifold.inner_mgradient]
  rfl

end JainFirst.Floer.V5.Morse3
