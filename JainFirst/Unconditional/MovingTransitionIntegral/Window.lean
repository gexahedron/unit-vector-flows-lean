module

public import JainFirst.Unconditional.MovingTransitionIntegral.Scalar
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! A common bounded transition interval controls both native integrals. The finite exceptional set projects to a null set on the lower boundary. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Unconditional.MovingTransitionIntegral

open Floer Floer.FixedTransition Floer.PlanarGraphContinuation
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving
  ContinuationHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Plane" => ℝ × ℝ
local notation "PathM" => C(ChordInterval, M)
local notation "Projection" => C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯

variable {σ₀ σ₁ : ℝ → ℝ}

/-- The parameter may be the neck itself or its affine perturbation factor.
Neither the integrals nor the pointwise convergence require an energy identity. -/
theorem term_limit (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (D : ℝ → ContinuationData form) (ρ : ℝ → ℝ → ℝ)
    (hD : Continuous (fun p : (ℝ × Plane) × M ↦ (D p.1.1).curvature p.1.2 p.2))
    (hρ : Continuous (fun p : ℝ × ℝ ↦ deriv (ρ p.1) p.2))
    {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {R l r : ℝ} {Hm Hp : ℝ → M → ℝ}
    (hcyl : ∀ t ∈ insert a₀ (range a), (D t).CylindricalEnds R Hm Hp)
    (hcl : ∀ t ∈ insert a₀ (range a), ClockEnds (ρ t) R l r)
    (v : ℕ → Plane → M) (u : Plane → M)
    (hv : ∀ n, Continuous (v n))
    {C : Set M} (hC : IsCompact C) (hc : ∀ n, MapsTo (v n) closedStrip C)
    {Z : Set Plane} (hZ : Z.Finite)
    (ht : ∀ z ∈ closedStrip, z ∉ Z → Tendsto (fun n ↦ v n z) atTop (𝓝 (u z))) :
    Tendsto (fun n ↦ termAt π σ₀ σ₁ (ρ (a n)) (D (a n)) (v n)) atTop
      (𝓝 (termAt π σ₀ σ₁ (ρ a₀) (D a₀) u)) := by
  let W := Icc (-R) R
  let S := W ×ˢ Ioo (0 : ℝ) 1
  let A := W ×ˢ Icc (0 : ℝ) 1
  have hw : IsCompact W := isCompact_Icc
  have hA : IsCompact A := hw.prod isCompact_Icc
  have hSA : S ⊆ A := prod_mono subset_rfl Ioo_subset_Icc_self
  have hclosed : S ⊆ closedStrip := fun _ hz ↦ (hSA hz).2
  have hzero : volume Z = 0 := by
    rw [Measure.volume_eq_prod]
    exact hZ.measure_zero _
  have hcurv := scalar_limit (measurableSet_Icc.prod measurableSet_Ioo)
    (ne_of_lt ((measure_mono hSA).trans_lt hA.measure_lt_top)) hSA hA hzero hC ha
    (fun t ↦ (D t).curvature) hD v u hv (fun n ↦ (hc n).mono_left hclosed)
    (fun z hz ↦ ht z (hclosed hz))
  let F (t s : ℝ) (x : M) := deriv (ρ t) s * primitive σ₀ σ₁ (π x).1
  have hF : Continuous (fun p : (ℝ × ℝ) × M ↦ F p.1.1 p.1.2 p.2) :=
    (hρ.comp continuous_fst).mul
      ((continuous_primitive h₀.continuous h₁.continuous).comp
        (π.contMDiff.continuous.comp continuous_snd).fst)
  have hlo (s : ℝ) : (s, (0 : ℝ)) ∈ closedStrip := ⟨le_rfl, zero_le_one⟩
  have hline := scalar_limit measurableSet_Icc hw.measure_lt_top.ne subset_rfl hw
    ((hZ.image Prod.fst).measure_zero volume) hC ha F hF
    (fun n s ↦ v n (s,0)) (fun s ↦ u (s,0))
    (fun n ↦ (hv n).comp (continuous_id.prodMk continuous_const))
    (fun n s _ ↦ hc n (hlo s))
    (fun s _ hs ↦ ht (s,0) (hlo s) (fun hz ↦ hs ⟨(s,0),hz,rfl⟩))
  have hsupp (t : ℝ) (hm : t ∈ insert a₀ (range a)) (w : Plane → M) :
      termAt π σ₀ σ₁ (ρ t) (D t) w =
        (∫ s in W, F t s (w (s,0))) - (∫ z in S, (D t).curvature z (w z)) := by
    unfold termAt
    congr 1
    · symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro s hs
      simp only [F,(hcl t hm).zero_deriv hs,zero_mul]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (show MeasurableSet openStrip from (isOpen_Ioo.preimage continuous_snd).measurableSet)
      (show S ⊆ openStrip from fun _ hz ↦ hz.2)
    exact fun z hz ↦ (hcyl t hm).curvature_eq_zero (fun h' ↦ hz.2 ⟨h', hz.1⟩) (w z)
  rw [hsupp _ (mem_insert _ _)]
  exact (hline.sub hcurv).congr' (Eventually.of_forall fun n ↦
    (hsupp _ (mem_insert_of_mem _ (mem_range_self n)) (v n)).symm)

end JainFirst.Unconditional.MovingTransitionIntegral
