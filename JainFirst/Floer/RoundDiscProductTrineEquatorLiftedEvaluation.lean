module

public import JainFirst.Floer.RoundDiscProductEquatorLiftedEvaluation
public import JainFirst.Floer.RoundDiscProductTrineEquatorSection
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.RoundTrineDiscLiftedEvaluation
import all JainFirst.Floer.RoundDiscProductTrineEquatorSection
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
import TauCeti.Geometry.Manifold.ExtChartAt

/-! Lift the actual first marked trace of the fixed trine–equator product to
its true smooth product brane, and take its literal centered extended chart. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 150000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

local notation "T" => RoundTrineAmbientModel
local notation "Mₜ" => (Fin 3 → ℝ)
local notation "Mₑ" => EuclideanSpace ℝ (Fin 1)
local notation "Iₜ" => 𝓘(ℝ, Mₜ)
local notation "Iₑ" => (𝓡 1)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "E(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
local notation "m(" hq "," d "," a ")" =>
  roundDiscProductMap (RoundTrineDiscOffShellChart.map d) (roundDiscEquatorNativeMap hq a)
local notation "ιₑ" => (fun a : Circle ↦ Subtype.val (roundDiscSphereEquatorPoint a))
local notation "Iₚ" => ModelWithCorners.prod Iₜ Iₑ

/-- The native product lift evaluates in the literal product `extChartAt`,
not just the affine split-plane trace. Its derivative is onto on the kernel
of the very same actual sliced physical product derivative. -/
theorem exists_roundTrineEquatorNativeLiftedEvaluation (hq : 2 < q) (i : Fin 3)
    {g : TriangleRotationGroup} (d : RoundTrineDiscOffShellChart hq i g) (a : Circle) :
    ∃ (U : Set W(i)) (y : TrineLevel × Circle)
      (eval : (roundTrineEquatorNativeSlice hq i).ker → Mₜ × Mₑ),
      IsOpen U ∧ 0 ∈ U ∧ eval 0 = 0 ∧
      (y.1.val, ιₑ y.2) = m(hq,d,a) 0 1 ∧
      (∀ x : (roundTrineEquatorNativeSlice hq i).ker, x.val ∈ U →
        ∃ z : TrineLevel × Circle, (z.1.val, ιₑ z.2) = m(hq,d,a) x.val 1 ∧
          z ∈ (extChartAt Iₚ y).source ∧
          eval x = extChartAt Iₚ y z - extChartAt Iₚ y y) ∧
      HasFDerivAt eval (fderiv ℝ eval 0) 0 ∧ ∀ v : Mₜ × Mₑ,
        ∃ x : (roundTrineEquatorNativeSlice hq i).ker,
          roundTrineEquatorNativeSlicedDerivative hq i x = 0 ∧ fderiv ℝ eval 0 x = v := by
  let E := E(i)
  let σ₁ := roundTrineDiscAmbientSlice hq i
  let σ := roundTrineEquatorNativeSlice hq i
  let A := roundTrineDiscAmbientSlicedResidualL hq i
  let l := (roundTrineDiscAmbientWeakEquiv hq i).toContinuousLinearMap
  have hL : ∀ a : TrineSplitPlane, ∃ x : σ₁.ker,
      A x = 0 ∧ roundTrineDiscAffineTraceFromWeakL hq i l σ₁.ker x = a := by
    intro a
    obtain ⟨x, hx, ha⟩ := (roundTrineDiscAmbientSliced_regular hq i).2.2.1 a
    exact ⟨x, hx, (congrArg (fun L ↦ L x) (roundTrineDiscEndpoint_sameFirstTrace hq i)).trans ha⟩
  obtain ⟨U₁, y₁, eval₁, ho₁, h₀₁, _, hy₁, he₀₁, hEval₁, hDer₁, hOnto₁⟩ :=
    exists_roundTrineDiscLiftedEvaluation_of_weakReadout
      (X := RoundTrineDiscAmbientGraph (q := q) i) (Y := Lp T q μ)
      hq i g d.e d.e_smooth d.e_derivative d.open_U (d.core_subset d.zero_core)
      l d.region_mapsTo d.map d.map_readout σ₁.ker A hL
  obtain ⟨U₂, eval₂, ho₂, h₀₂, he₀₂, hEval₂, hDer₂, hOnto₂⟩ :=
    exists_roundDiscEquatorNativeLiftedEvaluation hq a
  let y := (y₁, a)
  let U := E ⁻¹' (U₁ ×ˢ U₂)
  let G := roundDiscProductSliceEquiv (Q := roundDiscEquatorNativePlanes) σ₁
  let eval (x : σ.ker) := (eval₁ (G x).1, eval₂ (G x).2)
  have hG₀ : G 0 = 0 := G.map_zero
  have hEval0 : eval 0 = 0 := by
    change (eval₁ (G 0).1, eval₂ (G 0).2) = _
    rw [hG₀]
    exact Prod.ext he₀₁ he₀₂
  let X₁ := σ₁.ker
  let X₂ := RoundDiscEquatorNativeGraph (q := q)
  let : NormedSpace ℝ X₁ := SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) σ₁.ker
  let : NormedSpace ℝ X₂ := SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ)
    (RealCompactDiscW1p (p := (q : ℝ≥0∞)) roundDiscEquatorNativePlanes)
  let D₁ : X₁ →L[ℝ] Mₜ := fderiv ℝ eval₁ 0
  let D₂ : X₂ →L[ℝ] Mₑ := fderiv ℝ eval₂ 0
  have hD₁ : HasFDerivAt eval₁ D₁ (0 : X₁) := hDer₁
  have hD₂ : HasFDerivAt eval₂ D₂ (0 : X₂) := hDer₂
  have hD₁₂ : HasFDerivAt (Prod.map eval₁ eval₂) (D₁.prodMap D₂) ((0 : X₁), (0 : X₂)) :=
    HasFDerivAt.prodMap (𝕜 := ℝ) (E := X₁) (F := Mₜ) (G := X₂) (G' := Mₑ)
      ((0 : X₁), (0 : X₂)) hD₁ hD₂
  let X := (roundDiscProductSlice (Q := roundDiscEquatorNativePlanes) σ₁).ker
  let : NormedSpace ℝ X := SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ)
    (roundDiscProductSlice (Q := roundDiscEquatorNativePlanes) σ₁).ker
  let gL : X →L[ℝ] (X₁ × X₂) := G.toContinuousLinearMap
  let D : X →L[ℝ] (Mₜ × Mₑ) := (D₁.prodMap D₂).comp gL
  have HD : HasFDerivAt eval D 0 := by
    have H : HasFDerivAt (Prod.map eval₁ eval₂) (D₁.prodMap D₂) (gL (0 : X)) := by
      change HasFDerivAt (Prod.map eval₁ eval₂) (D₁.prodMap D₂) (G 0)
      rwa [hG₀]
    have hG := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := X) (F := X₁ × X₂)
      (x := (0 : X)) gL
    exact H.comp (0 : X) hG
  refine ⟨U, y, eval, (ho₁.prod ho₂).preimage E.continuous, ?_, hEval0, ?_, ?_, ?_, ?_⟩
  · change E 0 ∈ U₁ ×ˢ U₂
    rw [E.map_zero]
    exact ⟨h₀₁, h₀₂⟩
  · change (y₁.val, ιₑ a) = (d.map (E 0).1 1, roundDiscEquatorNativeMap hq a (E 0).2 1)
    rw [E.map_zero]
    change (y₁.val, ιₑ a) = (d.map 0 1, roundDiscEquatorNativeMap hq a 0 1)
    rw [roundDiscEquatorNativeMap_zero]
    exact Prod.ext hy₁ rfl
  · intro x hx
    have he := roundDiscProductSliceEquiv_val σ₁ x
    change ((G x).1.val, (G x).2) = E x.val at he
    change E x.val ∈ U₁ ×ˢ U₂ at hx
    rw [← he] at hx
    obtain ⟨z₁, hz₁, hSrc₁, hval₁⟩ := hEval₁ (G x).1 hx.1
    obtain ⟨z₂, hz₂, hSrc₂, hval₂⟩ := hEval₂ (G x).2 hx.2
    refine ⟨(z₁, z₂), ?_, ?_, ?_⟩
    · change (z₁.val, ιₑ z₂) = (d.map (E x.val).1 1, roundDiscEquatorNativeMap hq a (E x.val).2 1)
      rw [← he]
      exact Prod.ext hz₁ hz₂
    · rw [extChartAt_prod, PartialEquiv.prod_source]
      exact ⟨hSrc₁, hSrc₂⟩
    · rw [extChartAt_prod_apply, extChartAt_prod_apply]
      exact Prod.ext hval₁ hval₂
  · simpa only [HD.fderiv] using HD
  · intro v
    obtain ⟨x₁, hx₁, hv₁⟩ := hOnto₁ v.1
    obtain ⟨x₂, hx₂, hv₂⟩ := hOnto₂ v.2
    let x := G.symm (x₁, x₂)
    have he : G x = (x₁, x₂) := G.apply_symm_apply _
    have hE := roundDiscProductSliceEquiv_val σ₁ x
    change ((G x).1.val, (G x).2) = E x.val at hE
    rw [he] at hE
    refine ⟨x, ?_, ?_⟩
    · change roundDiscProductResidual (roundTrineAmbientResidualL i) roundDiscEquatorNativeResidual x.val = 0
      apply (roundDiscProductResidual_eq_zero _ _ _).2
      rw [← hE]
      exact ⟨hx₁, hx₂⟩
    · rw [HD.fderiv]
      change (fderiv ℝ eval₁ 0 (G x).1, fderiv ℝ eval₂ 0 (G x).2) = v
      rw [he]
      exact Prod.ext hv₁ hv₂

end JainFirst.NativeInterface.V2
