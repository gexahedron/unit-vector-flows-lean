module

public import JainFirst.Native.BlockG2Defect
public import JainFirst.NativeInterface.Analysis
import all JainFirst.Native.BlockG2Preglue
import all JainFirst.StripGluingLp
import all JainFirst.StripGluingSmooth
import all TauCeti.Geometry.Symplectic.Floer.Pregluing
import all TauCeti.Geometry.Symplectic.Floer.Linearization.Basic

/-!
# The block neck error in the growing weighted target norm

This constructs actual `Lp` representatives of the geometric pregluing error,
including the factor `exp (σ * |s|)` used in the frozen raw coordinates. The
coefficient and maps are the actual pushed-forward product structure and native
strip maps. The error is localized to the neck, where the common chart is valid.

The resulting `PreglueErrorAcceptance` is a target-norm estimate, not a proof of
nonlinear chart coverage or uniform inverses. Identifying this localized target
frame with the full native nonlinear gluing chart remains explicit in the audit.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 TauCeti.Floer TauCeti.StripSobolev
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Slice.Block

private abbrev neckSet : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

section Coordinates

variable {t : ℝ} {input output : Chord t} (p : Corner t)
  {n : ℕ}
  (ψ : PartialDiffeomorph (sphereProductModel (Fin 3))
    𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
  (u : NativeInterface.Strip (cornerChord p) output)
  (v : NativeInterface.Strip input (cornerChord p))

/-- The localized actual coordinate pregluing error in the frozen growing target weight. -/
def weightedNeckError (σ R : ℝ) : ℝ × ℝ → BoundaryCoordinates n :=
  neckSet.indicator fun z ↦ Real.exp (σ * |z.1|) •
    (stripEndSymplecticForm n).floerOperator
      (fun _ ↦ (potentialProductStructure (Fin 3)).chartPushforward
        ψ.toOpenPartialHomeomorph) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R) z

private theorem measurable_weightedNeckError (σ R : ℝ)
    (hneck : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1,
      stripMap u.map (z + (R, 0)) ∈ ψ.source ∧
        stripMap v.map (z - (R, 0)) ∈ ψ.source ∧
        preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R z ∈ ψ.target) :
    AEStronglyMeasurable (weightedNeckError p ψ u v σ R) stripMeasure := by
  have hN : IsOpen neckSet := isOpen_Ioo.prod isOpen_Ioo
  have hsub : neckSet ⊆ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, Ioo_subset_Icc_self hz.2⟩
  have huR : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3)) ∞
      (fun z ↦ stripMap u.map (z + (R, 0))) neckSet :=
    u.smooth.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ by
        change z.2 + 0 ∈ Icc (0 : ℝ) 1
        simpa only [add_zero] using Ioo_subset_Icc_self hz.2)
  have hvR : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3)) ∞
      (fun z ↦ stripMap v.map (z - (R, 0))) neckSet :=
    v.smooth.comp (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ by
        change z.2 - 0 ∈ Icc (0 : ℝ) 1
        simpa only [sub_zero] using Ioo_subset_Icc_self hz.2)
  have huc : ContDiffOn ℝ ∞ (fun z ↦ ψ (stripMap u.map (z + (R, 0)))) neckSet :=
    (ψ.contMDiffOn.comp huR (fun z hz ↦ (hneck z (hsub hz)).1)).contDiffOn
  have hvc : ContDiffOn ℝ ∞ (fun z ↦ ψ (stripMap v.map (z - (R, 0)))) neckSet :=
    (ψ.contMDiffOn.comp hvR (fun z hz ↦ (hneck z (hsub hz)).2.1)).contDiffOn
  let w := preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R
  have hw : ContDiffOn ℝ ∞ w neckSet := by
    have heq : w = fun z ↦
        pregluingCutoff z.1 • ψ (stripMap u.map (z + (R, 0))) +
          pregluingCutoff (-z.1) • ψ (stripMap v.map (z - (R, 0))) := by
      funext z
      simp only [w, preglue, Function.comp_apply, sub_zero, zero_add]
    rw [heq]
    exact ((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn.smul huc).add
      ((contDiff_pregluingCutoff.comp contDiff_fst.neg).contDiffOn.smul hvc)
  have hD : ContinuousOn (fderiv ℝ w) neckSet :=
    hw.continuousOn_fderiv_of_isOpen hN (by simp)
  have hA : ContinuousOn
      (fun z ↦ (potentialProductStructure (Fin 3)).chartPushforward
        ψ.toOpenPartialHomeomorph (w z)) neckSet :=
    ((potentialProductStructure (Fin 3)).contDiffOn_chartPushforward
      ψ.contMDiffOn ψ.symm.contMDiffOn).continuousOn.comp hw.continuousOn
        (fun z hz ↦ (hneck z (hsub hz)).2.2)
  have hDs : ContinuousOn (fun z ↦ fderiv ℝ w z (1, 0)) neckSet :=
    hD.clm_apply continuousOn_const
  have hDt : ContinuousOn (fun z ↦ fderiv ℝ w z (0, 1)) neckSet :=
    hD.clm_apply continuousOn_const
  have hF : ContinuousOn
      ((stripEndSymplecticForm n).floerOperator
        (fun _ ↦ (potentialProductStructure (Fin 3)).chartPushforward
          ψ.toOpenPartialHomeomorph) (fun _ _ ↦ 0) (fun _ _ ↦ 0) w) neckSet := by
    have heq : (stripEndSymplecticForm n).floerOperator
        (fun _ ↦ (potentialProductStructure (Fin 3)).chartPushforward
          ψ.toOpenPartialHomeomorph) (fun _ _ ↦ 0) (fun _ _ ↦ 0) w =
        fun z ↦ fderiv ℝ w z (1, 0) +
          (potentialProductStructure (Fin 3)).chartPushforward
            ψ.toOpenPartialHomeomorph (w z) (fderiv ℝ w z (0, 1)) := by
      funext z
      simp only [SymplecticForm.floerOperator_def,
        SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
        stdComplexLineReal_eq, stdComplexLineImag_eq]
    rw [heq]
    exact hDs.add (hA.clm_apply hDt)
  have hwgt : Continuous (fun z : ℝ × ℝ ↦ Real.exp (σ * |z.1|)) := by fun_prop
  exact (aestronglyMeasurable_indicator_iff hN.measurableSet).mpr
    ((hwgt.continuousOn.smul hF).aestronglyMeasurable hN.measurableSet)

end Coordinates

/-- The actual block pregluing neck error has the frozen exponential target-norm
acceptance, with any nonnegative growing weight and every `Lp` exponent at least one.
The `Lp` values agree almost everywhere with the specified geometric error formula. -/
theorem exists_growing_preglueErrorAcceptance {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) {input output : Chord t}
    (u : NativeInterface.Strip (cornerChord p) output)
    (v : NativeInterface.Strip input (cornerChord p)) (σ : ℝ) (hσ : 0 ≤ σ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    let n := finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1))
    ∃ (ψ : PartialDiffeomorph (sphereProductModel (Fin 3))
      𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates n))
      (e : ℝ → Lp (BoundaryCoordinates n) q stripMeasure),
      p.val ∈ ψ.source ∧ ψ p.val = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (TiltedTorus.vertexTorus t) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage trine P₁ ∧ Disjoint (boundaryPlane n) P₁ ∧
      NativeInterface.PreglueErrorAcceptance e ∧
      ∀ᶠ R : ℝ in atTop, (e R : ℝ × ℝ → BoundaryCoordinates n) =ᵐ[stripMeasure]
        weightedNeckError p ψ u v σ R := by
  classical
  obtain ⟨ψ, P₁, hp, hzero, hlo, hhi, hdisj, δ, hδ, K, hK, herror⟩ :=
    exists_commonChart_neckError ht0 ht p u v
  have hlimu := native_end_limit u (p := p.val) rfl
  have hlimv := native_start_limit v (p := p.val) rfl
  have hneck := StripGluing.eventually_commonChart_preglue_mem_target
    ψ.toOpenPartialHomeomorph hp hzero hlimu hlimv
  let A := Real.exp σ * K * (2 : ℝ) ^ (1 / q.toReal)
  have hA : 0 < A := by dsimp [A]; positivity
  have hex : ∀ᶠ R : ℝ in atTop, ∃ e : Lp _ q stripMeasure,
      (e : ℝ × ℝ → _) =ᵐ[stripMeasure] weightedNeckError p ψ u v σ R ∧
        ‖e‖ ≤ A * Real.exp (-(δ * R)) := by
    filter_upwards [herror, hneck] with R herr hn
    have hbound : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ‖weightedNeckError p ψ u v σ R z‖ ≤
          (Real.exp σ * K) * Real.exp (-(δ * R)) := by
      intro z hz
      by_cases hzin : z ∈ neckSet
      · rw [weightedNeckError, indicator_of_mem hzin, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        have hw : Real.exp (σ * |z.1|) ≤ Real.exp σ := by
          apply Real.exp_le_exp.mpr
          have hzs : |z.1| ≤ 1 := abs_le.mpr hz.1
          nlinarith
        exact (mul_le_mul hw (herr.2.2.2 z ⟨hz.1, hzin.2⟩)
          (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
      · rw [weightedNeckError, indicator_of_notMem hzin, norm_zero]
        positivity
    have hsupp : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 1 < |z.1| →
        weightedNeckError p ψ u v σ R z = 0 := by
      intro z hz hs
      apply indicator_of_notMem
      intro hzn
      exact (not_lt_of_ge (abs_le.mpr ⟨hzn.1.1.le, hzn.1.2.le⟩)) hs
    obtain ⟨e, he, hnorm⟩ := StripGluing.exists_stripLp_of_neck_bound
      (measurable_weightedNeckError p ψ u v σ R hn) (by positivity) hbound hsupp q
    exact ⟨e, he, hnorm.trans_eq (by dsimp [A]; ring)⟩
  let e : ℝ → Lp _ q stripMeasure := fun R ↦
    if h : ∃ e : Lp _ q stripMeasure,
        (e : ℝ × ℝ → _) =ᵐ[stripMeasure] weightedNeckError p ψ u v σ R ∧
          ‖e‖ ≤ A * Real.exp (-(δ * R)) then h.choose else 0
  have he : ∀ᶠ R : ℝ in atTop,
      (e R : ℝ × ℝ → _) =ᵐ[stripMeasure] weightedNeckError p ψ u v σ R ∧
        ‖e R‖ ≤ A * Real.exp (-(δ * R)) := by
    filter_upwards [hex] with R hR
    simpa only [e, dite_eq_left hR] using hR.choose_spec
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp he
  exact ⟨ψ, P₁, e, hp, hzero, hlo, hhi, hdisj,
    ⟨A, δ, R₀, hA.le, hδ,
      fun R hR ↦ by simpa only [neg_mul] using (hR₀ R hR).2⟩,
    he.mono fun _ h ↦ h.1⟩

end JainFirst.Native.BlockG2
