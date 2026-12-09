module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice
public import JainFirst.Floer.RoundDiscProductFredholm
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice
import all JainFirst.Floer.RoundDiscProductFredholm
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube

/-! Indexed original lower three-factor Cartesian operator, with literal
Fredholm index five, and the original evaluation readout at the unique
fixed boundary mark. -/

public noncomputable section

open Complex Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 150000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "W₁" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "W₂" => RoundDiscEquatorNativeGraph (q := q)
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "L" => roundDiscEquatorModelLinear
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "H" => roundTorusMovingHemisphereDiscIndexedTargetEquiv (q := q)
local notation "g" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "d₁" => roundTorusMovingHemisphereDiscNativeResidual (q := q)
local notation "d₂" => roundDiscEquatorNativeResidual (q := q)
local notation "b₁" => (⟨1, by simp⟩ : K)

/-- The literal direct sum in the original indexed completed Lp target. -/
def roundTorusMovingHemisphereDiscIndexedResidual : U →L[ℝ] Lp E q μ :=
  (H).symm.toContinuousLinearMap.comp (((d₁).prodMap ((d₂).prodMap d₂)).comp (G).toContinuousLinearMap)

local notation "A" => roundTorusMovingHemisphereDiscIndexedResidual (q := q)

theorem roundTorusMovingHemisphereDiscIndexedResidual_read (x : U) :
    H (A x) = (d₁ (G x).1, d₂ (G x).2.1, d₂ (G x).2.2) := by
  unfold roundTorusMovingHemisphereDiscIndexedResidual
  exact (H).apply_symm_apply _

theorem roundTorusMovingHemisphereDiscIndexedResidual_zero_iff (x : U) :
    A x = 0 ↔ d₁ (G x).1 = 0 ∧ d₂ (G x).2.1 = 0 ∧ d₂ (G x).2.2 = 0 := by
  rw [← (H).injective.eq_iff, (H).map_zero, roundTorusMovingHemisphereDiscIndexedResidual_read]
  simp [Prod.ext_iff]

theorem roundTorusMovingHemisphereDiscIndexedResidual_regular (hq : 2 < q) :
    (A).IsFredholm ∧ (A).index = 5 ∧ Surjective (A) := by
  obtain ⟨hF₁, hI₁, hS₁⟩ := roundTorusMovingHemisphereDiscNativeResidual_regular hq
  obtain ⟨hF₂, hI₂, hS₂⟩ := roundDiscEquatorNativeResidual_regular hq
  have h := hF₁.prodMap (hF₂.prodMap hF₂)
  refine ⟨(h.comp_equiv G).equiv_comp (H).symm, ?_, ?_⟩
  · rw [roundTorusMovingHemisphereDiscIndexedResidual, ContinuousLinearMap.index_equiv_comp,
      ContinuousLinearMap.index_comp_equiv, index_prodMap_of_real_fredholm hF₁ (hF₂.prodMap hF₂),
      index_prodMap_of_real_fredholm hF₂ hF₂, hI₁, hI₂]
    norm_num
  · intro y
    obtain ⟨u0, hu0⟩ := hS₁ ((H y).1)
    obtain ⟨u1, hu1⟩ := hS₂ ((H y).2.1)
    obtain ⟨u2, hu2⟩ := hS₂ ((H y).2.2)
    refine ⟨(G).symm (u0, u1, u2), (H).injective ?_⟩
    rw [roundTorusMovingHemisphereDiscIndexedResidual_read, (G).apply_symm_apply]
    exact Prod.ext hu0 (Prod.ext hu1 hu2)

/-- The actual two-coordinate normalization in the first factor only. -/
def roundTorusMovingHemisphereDiscIndexedSlice (hq : 2 < q) : U →L[ℝ] (ℝ × ℝ) :=
  (roundTorusMovingHemisphereDiscScalarSlice hq).comp ((g).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ W₁ (W₂ × W₂)).comp (G).toContinuousLinearMap))

/-- The actual Cayley marked coordinate, including the factor one half
in the moving first component and the original full scale in the two
constant components. -/
def roundTorusMovingHemisphereDiscIndexedEvaluation (hq : 2 < q) : U →L[ℝ] (Fin 3 → ℝ) :=
  let v₁ : W₁ →L[ℝ] ℝ := (1 / 2 : ℝ) • (Complex.reCLM.comp ((L).toContinuousLinearMap.comp
    ((ContinuousMap.evalCLM ℝ b₁).comp (roundTorusMovingHemisphereDiscNativeValue hq))))
  let v₂ : W₂ →L[ℝ] ℝ := Complex.reCLM.comp ((L).toContinuousLinearMap.comp
    ((ContinuousMap.evalCLM ℝ b₁).comp (roundDiscEquatorNativeValue hq)))
  (ContinuousLinearMap.pi ![
    v₁.comp (ContinuousLinearMap.fst ℝ W₁ (W₂ × W₂)),
    v₂.comp ((ContinuousLinearMap.fst ℝ W₂ W₂).comp (ContinuousLinearMap.snd ℝ W₁ (W₂ × W₂))),
    v₂.comp ((ContinuousLinearMap.snd ℝ W₂ W₂).comp (ContinuousLinearMap.snd ℝ W₁ (W₂ × W₂)))]).comp
      (G).toContinuousLinearMap

theorem roundTorusMovingHemisphereDiscIndexedSlice_read (hq : 2 < q) (x : U) :
    roundTorusMovingHemisphereDiscIndexedSlice hq x =
      roundTorusMovingHemisphereDiscScalarSlice hq (g (G x).1) := by
  unfold roundTorusMovingHemisphereDiscIndexedSlice
  rfl

theorem roundTorusMovingHemisphereDiscIndexedEvaluation_read (hq : 2 < q) (x : U) :
    roundTorusMovingHemisphereDiscIndexedEvaluation hq x =
      ![(1 / 2 : ℝ) * (L (roundTorusMovingHemisphereDiscNativeValue hq (G x).1 b₁)).re,
        (L (roundDiscEquatorNativeValue hq (G x).2.1 b₁)).re,
        (L (roundDiscEquatorNativeValue hq (G x).2.2 b₁)).re] := by
  unfold roundTorusMovingHemisphereDiscIndexedEvaluation
  funext i
  fin_cases i <;> rfl

/-- Literal native modes are nonzero only in the chosen moving factor. -/
def roundTorusMovingHemisphereDiscIndexedOrbit (hq : 2 < q) (j : Fin 2) : U :=
  (G).symm ((g).symm (roundTorusMovingHemisphereDiscScalarOrbit hq j), 0, 0)

theorem roundTorusMovingHemisphereDiscIndexedOrbit_kernel (hq : 2 < q) (j : Fin 2) :
    A (roundTorusMovingHemisphereDiscIndexedOrbit hq j) = 0 := by
  rw [roundTorusMovingHemisphereDiscIndexedResidual_zero_iff, roundTorusMovingHemisphereDiscIndexedOrbit,
    (G).apply_symm_apply]
  refine ⟨?_, (d₂).map_zero, (d₂).map_zero⟩
  change (roundDiscEquatorTargetEquiv (q := q)).symm
    (compactDiscResidualL roundTorusMovingHemisphereDiscScalarPlanes
      (g ((g).symm (roundTorusMovingHemisphereDiscScalarOrbit hq j)))) = 0
  rw [(g).apply_symm_apply, (roundTorusMovingHemisphereDiscScalarOrbit_spec hq j).2.2, map_zero]

theorem roundTorusMovingHemisphereDiscIndexedSlice_orbits (hq : 2 < q) :
    roundTorusMovingHemisphereDiscIndexedSlice hq (roundTorusMovingHemisphereDiscIndexedOrbit hq 0) = (1, 0) ∧
      roundTorusMovingHemisphereDiscIndexedSlice hq (roundTorusMovingHemisphereDiscIndexedOrbit hq 1) = (0, 1) := by
  constructor
  · rw [roundTorusMovingHemisphereDiscIndexedSlice_read, roundTorusMovingHemisphereDiscIndexedOrbit,
      (G).apply_symm_apply, (g).apply_symm_apply]
    exact (roundTorusMovingHemisphereDiscScalarSlice_orbits hq).1
  · rw [roundTorusMovingHemisphereDiscIndexedSlice_read, roundTorusMovingHemisphereDiscIndexedOrbit,
      (G).apply_symm_apply, (g).apply_symm_apply]
    exact (roundTorusMovingHemisphereDiscScalarSlice_orbits hq).2

local notation "σ" => roundTorusMovingHemisphereDiscIndexedSlice

private theorem roundTorusMovingHemisphereDiscIndexedSlice_exists_kernel (hq : 2 < q) (r : ℝ × ℝ) :
    ∃ x : U, A x = 0 ∧ σ hq x = r := by
  let x₀ := roundTorusMovingHemisphereDiscIndexedOrbit hq 0
  let x₁ := roundTorusMovingHemisphereDiscIndexedOrbit hq 1
  refine ⟨r.1 • x₀ + r.2 • x₁, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, roundTorusMovingHemisphereDiscIndexedOrbit_kernel,
      roundTorusMovingHemisphereDiscIndexedOrbit_kernel, smul_zero, smul_zero, add_zero]
  · rw [map_add, map_smul, map_smul, (roundTorusMovingHemisphereDiscIndexedSlice_orbits hq).1,
      (roundTorusMovingHemisphereDiscIndexedSlice_orbits hq).2]
    exact Prod.ext (by simp) (by simp)

/-- The actual normalized lower linearization, on the true center slice. -/
def roundTorusMovingHemisphereDiscIndexedSlicedResidual (hq : 2 < q) :
    (σ hq).ker →L[ℝ] Lp E q μ := (A).comp (σ hq).ker.subtypeL

theorem roundTorusMovingHemisphereDiscIndexedSliced_regular (hq : 2 < q) :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) («E» := (σ hq).ker) («F» := Lp E q μ)
      (roundTorusMovingHemisphereDiscIndexedSlicedResidual hq) ∧
      ContinuousLinearMap.index (𝕜 := ℝ) («E» := (σ hq).ker) («F» := Lp E q μ)
      (roundTorusMovingHemisphereDiscIndexedSlicedResidual hq) = 3 ∧
      Surjective (roundTorusMovingHemisphereDiscIndexedSlicedResidual hq) ∧
      ∀ a : Fin 3 → ℝ, ∃ x : (σ hq).ker, roundTorusMovingHemisphereDiscIndexedSlicedResidual hq x = 0 ∧
        roundTorusMovingHemisphereDiscIndexedEvaluation hq x.val = a := by
  let s := σ hq
  have hs : Surjective s := fun y ↦ (roundTorusMovingHemisphereDiscIndexedSlice_exists_kernel hq y).imp
    (fun _ h ↦ h.2)
  let e := s.toLinearMap.quotKerEquivOfSurjective hs
  have hfinite : FiniteDimensional ℝ (U ⧸ s.ker) :=
    @LinearEquiv.finiteDimensional ℝ (ℝ × ℝ) _ _ _ (U ⧸ s.ker) _ _ e.symm inferInstance
  let : s.ker.CoFG := hfinite
  obtain ⟨hF, hI, hS⟩ := roundTorusMovingHemisphereDiscIndexedResidual_regular hq
  let i := s.ker.subtypeL
  have hiF : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) («E» := s.ker) («F» := U) i :=
    Submodule.isFredholm_subtypeL s.isClosed_ker
  have hI' : ContinuousLinearMap.index (𝕜 := ℝ) («E» := s.ker) («F» := U) i = -2 := by
    rw [ContinuousLinearMap.index_def, show i.toLinearMap = s.ker.subtype from rfl,
      LinearMap.index_subtype, e.finrank_eq, Module.finrank_prod]
    norm_num
  have hIdx : ContinuousLinearMap.index (𝕜 := ℝ) («E» := s.ker) («F» := Lp E q μ)
      (roundTorusMovingHemisphereDiscIndexedSlicedResidual hq) = 3 := by
    change ContinuousLinearMap.index (𝕜 := ℝ) («E» := s.ker) («F» := Lp E q μ) ((A).comp i) = 3
    calc
      _ = ContinuousLinearMap.index (𝕜 := ℝ) («E» := U) («F» := Lp E q μ) (A) +
          ContinuousLinearMap.index (𝕜 := ℝ) («E» := s.ker) («F» := U) i := by
        simpa only [ContinuousLinearMap.index_def] using hF.index_comp hiF
      _ = 3 := by rw [hI, hI']; norm_num
  refine ⟨hF.comp hiF, hIdx, ?_, ?_⟩
  · intro y
    obtain ⟨u, hu⟩ := hS y
    obtain ⟨v, hv, hvs⟩ := roundTorusMovingHemisphereDiscIndexedSlice_exists_kernel hq (s u)
    have hmem : u - v ∈ s.ker := by
      change s (u - v) = 0
      rw [map_sub, hvs, sub_self]
    refine ⟨⟨u - v, hmem⟩, ?_⟩
    change A (u - v) = y
    rw [map_sub, hv, sub_zero, hu]
  · intro a
    obtain ⟨w, hw, hwe⟩ := (roundTorusMovingHemisphereDiscScalarSliced_regular hq).2.2.2 (2 * a 0)
    let w₀ := (g).symm w.val
    let ke := roundDiscEquatorNativeKernelEquiv hq
    let w₁ := ke.symm (a 1)
    let w₂ := ke.symm (a 2)
    let x := (G).symm (w₀, w₁.val, w₂.val)
    have hx : G x = (w₀, w₁.val, w₂.val) := (G).apply_symm_apply _
    have hmem : x ∈ s.ker := by
      change σ hq x = 0
      rw [roundTorusMovingHemisphereDiscIndexedSlice_read, hx, (g).apply_symm_apply]
      exact w.property
    refine ⟨⟨x, hmem⟩, ?_, ?_⟩
    · change A x = 0
      rw [roundTorusMovingHemisphereDiscIndexedResidual_zero_iff, hx]
      refine ⟨?_, w₁.property, w₂.property⟩
      change (roundDiscEquatorTargetEquiv (q := q)).symm
        (compactDiscResidualL roundTorusMovingHemisphereDiscScalarPlanes (g w₀)) = 0
      rw [(g).apply_symm_apply]
      change compactDiscResidualL _ w.val = 0 at hw
      rw [hw, map_zero]
    · rw [roundTorusMovingHemisphereDiscIndexedEvaluation_read, hx,
        roundTorusMovingHemisphereDiscNativeValue_complex, (g).apply_symm_apply,
        roundDiscEquatorNativeKernel_value hq w₁, roundDiscEquatorNativeKernel_value hq w₂,
        ke.apply_symm_apply, ke.apply_symm_apply]
      change (roundTorusMovingHemisphereDiscScalarValue hq w.val b₁).re = 2 * a 0 at hwe
      rw [hwe, show (1 / 2 : ℝ) * (2 * a 0) = a 0 by ring]
      funext i
      fin_cases i <;> simp

end JainFirst.NativeInterface.V2
