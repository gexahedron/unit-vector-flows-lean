module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFields
public import TauCeti.Analysis.Fredholm.Restriction
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Topology.ContinuousMap.Algebra
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFields
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFredholm

/-! The exact two-real-dimensional centre slice of the selected moving
hemisphere and the residual/evaluation rank on its real native carrier. -/

public noncomputable section

open Complex Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 145000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundTorusMovingHemisphereDiscScalarPlanes
local notation "W" => CompactDiscW1p (p := (q : ℝ≥0∞)) P
local notation "D" => compactDiscResidualL (p := (q : ℝ≥0∞)) P
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "V" => roundTorusMovingHemisphereDiscScalarValue
local notation "b₀" => (⟨0, by simp⟩ : K)
local notation "b₁" => (⟨1, by simp⟩ : K)

/-- The literal native coordinate fixing the interior zero at the centre.
The signs and order normalize the two original physical orbit fields. -/
def roundTorusMovingHemisphereDiscScalarSlice (hq : 2 < q) : W →L[ℝ] (ℝ × ℝ) :=
  ((-Complex.imCLM).prod Complex.reCLM).comp ((ContinuousMap.evalCLM ℝ b₀).comp (V hq))

local notation "σ" => roundTorusMovingHemisphereDiscScalarSlice

theorem roundTorusMovingHemisphereDiscScalarSlice_apply (hq : 2 < q) (x : W) :
    σ hq x = (-(V hq x b₀).im, (V hq x b₀).re) := by
  unfold roundTorusMovingHemisphereDiscScalarSlice
  rfl

theorem roundTorusMovingHemisphereDiscScalarSlice_zero_iff (hq : 2 < q) (x : W) :
    σ hq x = 0 ↔ V hq x b₀ = 0 := by
  rw [roundTorusMovingHemisphereDiscScalarSlice_apply]
  constructor
  · intro h
    apply Complex.ext
    · exact congrArg Prod.snd h
    · have he := congrArg Prod.fst h
      simpa only [Prod.fst_zero, neg_eq_zero, Complex.zero_im] using he
  · intro h
    rw [h, Complex.zero_im, Complex.zero_re, neg_zero]
    rfl

/-- Chosen original mode, with the exact native raw field and orbit equations
supplied by the smooth boundary-compatible generator. -/
def roundTorusMovingHemisphereDiscScalarOrbit (hq : 2 < q) (j : Fin 2) : W :=
  (exists_roundTorusMovingHemisphereDiscScalarOrbit hq j).choose

theorem roundTorusMovingHemisphereDiscScalarOrbit_spec (hq : 2 < q) (j : Fin 2) :
    ((roundTorusMovingHemisphereDiscScalarOrbit hq j).val : ℂ → ℂ × ℂ × ℂ) =ᵐ[μ]
      jet (roundTorusMovingHemisphereDiscScalarOrbitField j) ∧
      (∀ z : K, V hq (roundTorusMovingHemisphereDiscScalarOrbit hq j) z =
        roundTorusMovingHemisphereDiscScalarOrbitField j z) ∧
      D (roundTorusMovingHemisphereDiscScalarOrbit hq j) = 0 :=
  (exists_roundTorusMovingHemisphereDiscScalarOrbit hq j).choose_spec

theorem roundTorusMovingHemisphereDiscScalarSlice_orbits (hq : 2 < q) :
    σ hq (roundTorusMovingHemisphereDiscScalarOrbit hq 0) = (1, 0) ∧
      σ hq (roundTorusMovingHemisphereDiscScalarOrbit hq 1) = (0, 1) := by
  constructor
  · rw [roundTorusMovingHemisphereDiscScalarSlice_apply,
      (roundTorusMovingHemisphereDiscScalarOrbit_spec hq 0).2.1 b₀]
    simp [roundTorusMovingHemisphereDiscScalarOrbitField]
  · rw [roundTorusMovingHemisphereDiscScalarSlice_apply,
      (roundTorusMovingHemisphereDiscScalarOrbit_spec hq 1).2.1 b₀]
    simp [roundTorusMovingHemisphereDiscScalarOrbitField]

/-- Every pair of slice values has a correction in the *literal* residual kernel. -/
theorem roundTorusMovingHemisphereDiscScalarSlice_exists_kernel (hq : 2 < q) (y : ℝ × ℝ) :
    ∃ x : W, D x = 0 ∧ σ hq x = y := by
  let x₀ := roundTorusMovingHemisphereDiscScalarOrbit hq 0
  let x₁ := roundTorusMovingHemisphereDiscScalarOrbit hq 1
  refine ⟨y.1 • x₀ + y.2 • x₁, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, (roundTorusMovingHemisphereDiscScalarOrbit_spec hq 0).2.2,
      (roundTorusMovingHemisphereDiscScalarOrbit_spec hq 1).2.2, smul_zero, smul_zero, add_zero]
  · rw [map_add, map_smul, map_smul, (roundTorusMovingHemisphereDiscScalarSlice_orbits hq).1,
      (roundTorusMovingHemisphereDiscScalarSlice_orbits hq).2]
    exact Prod.ext (by simp) (by simp)

def roundTorusMovingHemisphereDiscScalarSlicedResidual (hq : 2 < q) :
    (σ hq).ker →L[ℝ] Lp ℂ q μ :=
  (D).comp (σ hq).ker.subtypeL

def roundTorusMovingHemisphereDiscScalarSlicedEvaluation (hq : 2 < q) :
    (σ hq).ker →L[ℝ] ℝ :=
  Complex.reCLM.comp (((ContinuousMap.evalCLM ℝ b₁).comp (V hq)).comp (σ hq).ker.subtypeL)

/-- The actual centre-sliced residual is onto, with index one, and its
literal first-mark real readout is onto on that actual kernel. -/
theorem roundTorusMovingHemisphereDiscScalarSliced_regular (hq : 2 < q) :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := (σ hq).ker)
      (F := Lp ℂ q μ) (roundTorusMovingHemisphereDiscScalarSlicedResidual hq) ∧
      ContinuousLinearMap.index (𝕜 := ℝ) (E := (σ hq).ker)
        (F := Lp ℂ q μ) (roundTorusMovingHemisphereDiscScalarSlicedResidual hq) = 1 ∧
      Surjective (roundTorusMovingHemisphereDiscScalarSlicedResidual hq) ∧
      ∀ a : ℝ, ∃ x : (σ hq).ker, roundTorusMovingHemisphereDiscScalarSlicedResidual hq x = 0 ∧
        roundTorusMovingHemisphereDiscScalarSlicedEvaluation hq x = a := by
  let s := σ hq
  have hs : Surjective s := fun y ↦ (roundTorusMovingHemisphereDiscScalarSlice_exists_kernel hq y).imp
    (fun _ h ↦ h.2)
  let e := s.toLinearMap.quotKerEquivOfSurjective hs
  have hfinite : FiniteDimensional ℝ (W ⧸ s.ker) :=
    @LinearEquiv.finiteDimensional ℝ (ℝ × ℝ) _ _ _ (W ⧸ s.ker) _ _ e.symm inferInstance
  let : s.ker.CoFG := hfinite
  obtain ⟨hF, hI, hS⟩ := roundTorusMovingHemisphereDiscScalarResidual_regular hq
  let f := roundTorusMovingHemisphereDiscScalarSlicedResidual hq
  let i := s.ker.subtypeL
  have hiF : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := s.ker) (F := W) i :=
    Submodule.isFredholm_subtypeL s.isClosed_ker
  have hI' : ContinuousLinearMap.index (𝕜 := ℝ) (E := s.ker) (F := W) i = -2 := by
    rw [ContinuousLinearMap.index_def, show i.toLinearMap = s.ker.subtype from rfl,
      LinearMap.index_subtype, e.finrank_eq, Module.finrank_prod]
    norm_num
  have hIdx : ContinuousLinearMap.index (𝕜 := ℝ) (E := s.ker) (F := Lp ℂ q μ) f = 1 := by
    change ContinuousLinearMap.index (𝕜 := ℝ) (E := s.ker) (F := Lp ℂ q μ) ((D).comp i) = 1
    calc
      _ = ContinuousLinearMap.index (𝕜 := ℝ) (E := W) (F := Lp ℂ q μ) (D) +
          ContinuousLinearMap.index (𝕜 := ℝ) (E := s.ker) (F := W) i := by
        simpa only [ContinuousLinearMap.index_def] using hF.index_comp hiF
      _ = 1 := by rw [hI, hI']; norm_num
  refine ⟨hF.comp hiF, hIdx, ?_, ?_⟩
  · intro y
    obtain ⟨u, hu⟩ := hS y
    obtain ⟨v, hv, hvs⟩ := roundTorusMovingHemisphereDiscScalarSlice_exists_kernel hq (s u)
    have hmem : u - v ∈ s.ker := by
      change s (u - v) = 0
      rw [map_sub, hvs, sub_self]
    refine ⟨⟨u - v, hmem⟩, ?_⟩
    change D (u - v) = y
    rw [map_sub, hv, sub_zero, hu]
  · intro a
    obtain ⟨x, hx, hzero⟩ := exists_roundTorusMovingHemisphereDiscScalarMarkDirection hq
    have hmem : a • x ∈ s.ker := by
      change σ hq (a • x) = 0
      rw [roundTorusMovingHemisphereDiscScalarSlice_zero_iff, map_smul]
      change a • (V hq x b₀) = 0
      rw [hx b₀]
      exact smul_zero _
    refine ⟨⟨a • x, hmem⟩, ?_, ?_⟩
    · change D (a • x) = 0
      rw [map_smul, hzero, smul_zero]
    · change (V hq (a • x) b₁).re = a
      rw [map_smul]
      change (a • (V hq x b₁)).re = a
      rw [hx b₁]
      simp

end JainFirst.NativeInterface.V2
