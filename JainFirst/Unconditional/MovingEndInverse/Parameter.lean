module

public import JainFirst.Unconditional.MovingEndInverse.Merge
public import JainFirst.Unconditional.MovingEndInverse.Recoveries
public import JainFirst.Unconditional.MovingEndInverse.Plateau

/-! The parameter derivative on the retained member is the single active target cut. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Unconditional.MovingEndInverse


open JainFirst.Floer.V4

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

open JainFirst.StripGluing

variable {P Q : Bool → ℝ → Submodule ℝ V}

/-- Nothing survives a cut vanishing on the support of the homotopy variation. -/
theorem inactive_parameter (a : ℝ) (b : StripFibreMap Q (shiftedStripPlanes P a))
    (p : ℝ →L[ℝ] Y) (R : ℝ)
    (h : ∀ t, ∀ᵐ z ∂ν, R/2 < |z.1| → p t z = 0)
    (hb : ∀ z ∈ Floer.openStrip, |z.1| ≤ R/2 → b.toFun z = 0) :
    (nativeFibreCut 4 a b).comp p = 0 := by
  apply ContinuousLinearMap.ext
  intro t
  have he : b.targetMap 4 (p t) = 0 := by
    apply Lp.ext
    filter_upwards [b.targetMap_ae 4 (p t),h t,ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet,
      (Lp.coeFn_zero V 4 ν)] with z hz ht hs h₀
    rw [hz,h₀]
    rcases le_or_gt |z.1| (R/2) with hl | hl
    · rw [hb z hs hl]
      rfl
    · rw [ht hl,map_zero]
      rfl
  change nativeStripTranslateLp 4 (-a) (b.targetMap 4 (p t)) = 0
  rw [he,map_zero]

/-- At the member there is no translation in the actual coordinates. -/
theorem active_parameter (a : ℝ) (ha : a = 0)
    (b : StripFibreMap Q (shiftedStripPlanes P a))
    (p p₀ : ℝ →L[ℝ] Y)
    (h : ∀ t, ∀ᵐ z ∂ν, b.toFun z (p t z) = p₀ t z) :
    (nativeFibreCut 4 a b).comp p = p₀ := by
  subst a
  apply ContinuousLinearMap.ext
  intro t
  have he : b.targetMap 4 (p t) = p₀ t := by
    apply Lp.ext
    filter_upwards [b.targetMap_ae 4 (p t),h t] with z hz ht
    exact hz.trans ht
  change nativeStripTranslateLp 4 (-0) (b.targetMap 4 (p t)) = p₀ t
  rw [he,neg_zero]
  apply Lp.ext
  filter_upwards [nativeStripTranslateLp_ae 4 0 (p₀ t)] with z hz
  simpa only [show ((0,0):Point) = 0 from rfl,add_zero] using hz

theorem member_column (side : Bool) {R : ℝ} (hR : 0 < R)
    (X : Fin 3 → Planes) (a : Fin 3 → ℝ) (ha : a (outerIndex (!side)) = 0)
    (b : ∀ i, StripFibreMap Q (shiftedStripPlanes (X i) (a i)))
    (f : Fin 3 → Point → Endo)
    (hb : ∀ i, (b i).toFun = fun z ↦ threeStripTargetWeight R i
      (z.1 + -breakingCenter side R) • f i (z+(-breakingCenter side R,0)))
    (p : ℝ →L[ℝ] Y) (col : Fin 3 → ℝ →L[ℝ] Y)
    (hcol : ∀ i, i ≠ outerIndex (!side) → col i = 0)
    (hp : ∀ t, ∀ᵐ z ∂ν, R/2 < |z.1| → p t z = 0)
    (he : ∀ t, ∀ᵐ z ∂ν, f (outerIndex (!side)) (z+(-breakingCenter side R,0)) (p t z) =
      col (outerIndex (!side)) t z) :
    ∀ i, (col i).comp (parameterCut (outerIndex (!side)) i) =
      (nativeFibreCut 4 (a i) (b i)).comp p := by
  intro i
  by_cases hi : i = outerIndex (!side)
  · subst i
    simp only [parameterCut,ite_true,ContinuousLinearMap.comp_id]
    symm
    apply active_parameter _ ha
    intro t
    filter_upwards [hp t,he t] with z ht hz
    simp only [hb]
    rcases le_or_gt |z.1| (R/2) with hl | hl
    · rw [(outer_plateau hR (!side) (member_window side hl)).2.2,one_smul]
      exact hz
    · rw [ht hl,map_zero] at hz
      rw [ht hl,map_zero]
      exact hz
  · rw [hcol i hi,ContinuousLinearMap.zero_comp]
    symm
    apply inactive_parameter _ _ p R hp
    intro z _ hz
    simp only [hb,((outer_plateau hR (!side) (member_window side hz)).1 i hi).2,zero_smul]

end JainFirst.Native.StripAnalysis
