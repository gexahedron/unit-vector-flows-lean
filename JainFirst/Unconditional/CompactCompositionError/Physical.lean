module

public import JainFirst.Unconditional.CompactCompositionError.Decay
public import JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp
public import JainFirst.Unconditional.ContinuationPreglueResidual.Window
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly
import all JainFirst.Validation.HomotopyCompositionResidual.WindowFourths

/-! Membership and small norm in the original two-ended weighted space. No arbitrary value of a norm outside its domain enters the estimate. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open MeasureTheory JainFirst.NativeInterface.V2
  JainFirst.Validation.CompositionWindowFourths
  JainFirst.Validation.HomotopyCompositionResidual
open scoped ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "μ" => (volume.restrict openStrip)

open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
local notation "Λ" => HilbertParameters
variable {E V : Type} [Fintype E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A B : StripData (sphereProductForm (Dart E))}
  (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
  (bf br c : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {i o : C(ChordInterval, Dart E → UnitSphere)}
  {x : HamiltonianChord B L₀ L₁}
  (C : ChordFlowCoordinates B L₀ L₁ x.val V)
  (u : ContinuationStrip (Qf.family.data bf) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val o)
  (v : ContinuationStrip (Qr.family.data br) (fun _ ↦ L₀) (fun _ ↦ L₁) i x.val)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Xₛ" => (Dart E → EuclideanSpace ℝ (Fin 2))

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]
  (incl : SmoothEmbedding (sphereProductModel (Dart E)) 𝓘(ℝ, D) ∞ (Dart E → UnitSphere) D)

local notation "U" => splice C u.map v.map
local notation "H" => (fun T ↦ selectedCompactRelativeData Qf Qr bf br T c)
set_option synthInstance.maxHeartbeats 240000

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ V] in
theorem selected_memLp (δ : ℝ) {T : ℝ} (ht : 2 ≤ T) (hg : Good C u.map v.map T) :
    MemLp (weightedPhysical δ (physicalResidual incl (H T) (U T))) 4 μ := by
  have hω : (sphereProductForm (Dart E)).IsNondegenerate :=
    SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
  apply original_weightedPhysical_memLp_of_supported_closedStrip incl hω _ _ _ hg.smooth
    (measurableSet_residualWindow 0) (K := Icc (-1 : ℝ) 1 ×ˢ Width) _
    (isCompact_Icc.prod isCompact_Icc) (fun _ hz ↦ hz.2)
  · intro z hz h
    have hw : 1 < |z.1| := by
      exact lt_of_not_ge (fun he ↦ h (mem_residualWindow_iff.mpr ⟨by simpa using he,hz⟩))
    unfold physicalResidual
    rw [selected_off_window Qf Qr bf br c C u v ht hg hz hw,map_zero]
  · intro z hz
    obtain ⟨hw,hs⟩ := mem_residualWindow_iff.mp hz
    exact ⟨abs_le.mp (by simpa using hw),Ioo_subset_Icc_self hs⟩

theorem selected_physical_small {δ ρ : ℝ} (hδ : 0 ≤ δ)
    (hRate : EndpointRateSupplier B L₀ L₁ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, Good C u.map v.map T ∧
      ∃ e : StripLp (E := D) 4,
        (e : Point → D) =ᵐ[μ] weightedPhysical δ (physicalResidual incl (H T) (U T)) ∧
          ‖e‖ < ε := by
  obtain ⟨r, hr, _, M, hM, N, hN, hb⟩ :=
    selected_ambient_decay Qf Qr bf br c C u v incl hRate
  let d : ℝ → ℝ := fun T ↦ M * Real.exp (-(r * T)) + relativeScale T * N
  have hd : Tendsto d atTop (𝓝 0) := composition_bound_tendsto_zero hr M N
  have hsmall : Tendsto (fun T ↦ Real.exp δ * d T * (2 : ℝ) ^ (1 / (4 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (hd.const_mul (Real.exp δ)).mul_const ((2 : ℝ) ^ (1 / (4 : ℝ)))
  filter_upwards [hb, eventually_ge_atTop (2 : ℝ), hsmall.eventually (gt_mem_nhds hε),
      eventually_good C u.map v.map u.smooth v.smooth u.atInput v.atOutput] with T hbound ht hs hg
  have hm := selected_memLp Qf Qr bf br c C u v incl δ ht hg
  have hdT : 0 ≤ d T := add_nonneg (mul_nonneg hM.le (Real.exp_pos _).le)
    (mul_nonneg (relativeScale_nonneg _) hN.le)
  refine ⟨hg, hm.toLp _, hm.coeFn_toLp, lt_of_le_of_lt ?_ hs⟩
  have hB := mul_nonneg (Real.exp_pos δ).le hdT
  have h := norm_le_of_residualWindow (hm.toLp _) hm.coeFn_toLp 0 hB
  simp only [ENNReal.toReal_ofNat] at h
  apply h
  · intro z hz
    obtain ⟨hw,hz'⟩ := mem_residualWindow_iff.mp hz
    rw [sub_zero] at hw
    unfold weightedPhysical
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul _ (hbound z hz' hw) (norm_nonneg _) (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hδ hw)
  · intro z hz hw
    rw [sub_zero] at hw
    unfold weightedPhysical physicalResidual
    rw [selected_off_window Qf Qr bf br c C u v ht hg hz hw,map_zero,smul_zero]

end JainFirst.Unconditional.CompactCompositionError
