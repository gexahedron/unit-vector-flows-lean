module

public import JainFirst.Floer.RoundDiscProductTrineEquatorSectionMarked
public import JainFirst.Floer.RoundDiscProductTrineEquatorLiftedEvaluation
import all JainFirst.Floer.RoundDiscProductTrineEquatorSectionMarked
import all JainFirst.Floer.RoundDiscProductTrineEquatorLiftedEvaluation
import all JainFirst.Floer.RoundDiscProductConstantClass
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Choose one actual native neighbourhood for the exact trine–equator
physical section, normalized marked quotient, and curved first-mark lift. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 140000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "Jₑ" => TiltedTorus.sphereStructure
local notation "Jₚ" => discProductStructure triangleProductStructure Jₑ
local notation "V" => (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 1)
local notation "Iₗ" => ModelWithCorners.prod 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1)
local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "E(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
local notation "m(" hq "," d "," a ")" =>
  roundDiscProductMap (RoundTrineDiscOffShellChart.map d) (roundDiscEquatorNativeMap hq a)
local notation "f(" hq "," i "," d ")" =>
  roundDiscProductResidual (roundTrineDiscAmbientResidual hq i (RoundTrineDiscOffShellChart.e d)) roundDiscEquatorNativeResidual
local notation "Β(" i "," a ")" => roundDiscProductConstantClass (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i)
local notation "emb" => (fun z : TrineLevel × Circle ↦
  (Subtype.val (Prod.fst z), Subtype.val (roundDiscSphereEquatorPoint (Prod.snd z))))

local notation "σ(" hq "," i ")" => roundTrineEquatorNativeSlice hq i
local notation "Z(" hq "," i "," d ")" =>
  {x : LinearMap.ker (ContinuousLinearMap.toLinearMap (σ(hq,i))) // f(hq,i,d) (Subtype.val x) = 0}

/-- Exact section and original marked quotient with literal curved first-mark
readout on a common open neighbourhood of the fixed trine–equator disc. -/
structure RoundTrineEquatorPhysicalMarkedLift (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (a : Circle) where
  d : RoundTrineDiscOffShellChart hq i g
  U : Set W(i)
  core : Set W(i)
  y : TrineLevel × Circle
  zero_residual : f(hq,i,d) 0 = 0
  quotient : OpenPartialHomeomorph Z(hq,i,d) (DiscModuli Jₚ 1 Β(i,a))
  eval : (σ(hq,i)).ker → V
  open_U : IsOpen U
  zero_core : 0 ∈ core
  core_subset : core ⊆ U
  core_dense : U ⊆ closure core
  view_U : U ⊆ E(i) ⁻¹' (d.U ×ˢ roundDiscEquatorNativeRegion hq)
  tube : TubularChartRealization (I := Iₚ) closedDisc μ (q : ℝ≥0∞) jet
    (ContinuousLinearMap.id ℝ _) (W(i)).subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) U core m(hq,d,a)
  residual_smooth : ContDiffOn ℝ ∞ f(hq,i,d) U
  residual_derivative : HasFDerivAt f(hq,i,d) (roundTrineEquatorNativeDerivative (q := q) i) 0
  residual_physical : ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) Iₚ ∞ (m(hq,d,a) x) closedDisc ∧
    f(hq,i,d) x =ᵐ[μ] fun z ↦ roundDiscPhysicalResidual
      (m(hq,d,a) x) z (roundTrineEquatorNativeFrame hq i d a x z) Jₚ
  quotient_source : quotient.source = {x : Z(hq,i,d) | x.val.val ∈ U}
  zero_source : (⟨0, zero_residual⟩ : Z(hq,i,d)) ∈ quotient.source
  quotient_zero : quotient ⟨0, zero_residual⟩ = Quotient.mk _
    (roundDiscMarkedConstantProduct triangleProductStructure Jₑ (roundDiscSphereEquatorPoint a)
      (trineDiagonalBasis i) (triangleRotatedReference i g) (roundDiscSphereEquatorPoint a))
  quotient_readout : ∀ x : Z(hq,i,d), x ∈ quotient.source → ∃ v : MarkedDisc Jₚ 1 Β(i,a),
    (v.mark 0 : ℂ) = 1 ∧ quotient x = Quotient.mk _ v ∧ EqOn v.map.val (m(hq,d,a) x.val.val) closedDisc
  eval_center : emb y = m(hq,d,a) 0 1
  eval_zero : eval 0 = 0
  eval_readout : ∀ x : (σ(hq,i)).ker, x.val ∈ U → ∃ z : TrineLevel × Circle,
    emb z = m(hq,d,a) x.val 1 ∧ z ∈ (extChartAt Iₗ y).source ∧
      eval x = extChartAt Iₗ y z - extChartAt Iₗ y y
  eval_derivative : HasFDerivAt eval (fderiv ℝ eval 0) 0
  eval_kernel_onto : ∀ v : V,
    ∃ x : (σ(hq,i)).ker, roundTrineEquatorNativeSlicedDerivative hq i x = 0 ∧ fderiv ℝ eval 0 x = v

/-- Take the intersection of the actual section/quotient region with the
literal native marked evaluation region. No change of zero set, curve, mark or
linearized operator is made. -/
theorem exists_roundTrineEquatorPhysicalMarkedLift (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (a : Circle) :
    Nonempty (RoundTrineEquatorPhysicalMarkedLift hq i g a) := by
  obtain ⟨d, U, core, h₀, C, hU, hcore₀, hcore, hDense, hTube, hsmooth, hDer, hPhys,
    hCsrc, hC₀, hCref, hCrec⟩ := exists_roundTrineEquatorPhysicalMarkedSection hq i g a
  obtain ⟨V₀, y, eval, hV₀, hVzero, hEvalZero, hy, hEval, hEvalD, hEvalOnto⟩ :=
    exists_roundTrineEquatorNativeLiftedEvaluation hq i d a
  let E := E(i)
  let σ := roundTrineEquatorNativeSlice hq i
  let f := f(hq,i,d)
  let Z := {x : σ.ker // f x.val = 0}
  let R := E ⁻¹' (d.U ×ˢ roundDiscEquatorNativeRegion hq)
  obtain ⟨hEqOpen, hEqZero, hEqSub, _, _⟩ := roundDiscEquatorNative_tubularRealization hq a
  have hR : IsOpen R := (d.open_U.prod hEqOpen).preimage E.continuous
  have hR₀ : (0 : W(i)) ∈ R := by
    change E 0 ∈ d.U ×ˢ roundDiscEquatorNativeRegion hq
    rw [E.map_zero]
    exact ⟨d.core_subset d.zero_core, hEqSub hEqZero⟩
  let V' := V₀ ∩ R
  let U' := U ∩ V'
  let core' := V' ∩ core
  have hV' : IsOpen V' := hV₀.inter hR
  have hcore' : core' ⊆ U' := fun _ h ↦ ⟨hcore h.2, h.1⟩
  have hdense' : U' ⊆ closure core' := fun _ h ↦ hV'.inter_closure ⟨h.2, hDense h.1⟩
  let coord : Z → W(i) := fun x ↦ x.val.val
  have hcoord : Continuous coord :=
    (continuous_subtype_val : Continuous (Subtype.val : σ.ker → W(i))).comp
      (continuous_subtype_val : Continuous (Subtype.val : Z → σ.ker))
  let Ω : Set Z := coord ⁻¹' V'
  have hΩ : IsOpen Ω := hV'.preimage hcoord
  let C' := C.restr Ω
  have hs : C'.source = C.source ∩ Ω := OpenPartialHomeomorph.restr_source' C Ω hΩ
  have hs' : C'.source = coord ⁻¹' U' := by rw [hs, hCsrc]; rfl
  let x₀ : Z := ⟨0, h₀⟩
  have hx₀ : x₀ ∈ C'.source := (Set.ext_iff.1 hs x₀).2 ⟨hC₀, hVzero, hR₀⟩
  obtain ⟨rV, rT, r, hr, hRread, hRep, hSmooth, hRead, hInj⟩ := hTube
  refine ⟨{
    d := d, U := U', core := core', y := y, zero_residual := h₀, quotient := C', eval := eval
    open_U := hU.inter hV', zero_core := ⟨⟨hVzero, hR₀⟩, hcore₀⟩, core_subset := hcore'
    core_dense := hdense', view_U := fun _ h ↦ h.2.2
    tube := ⟨rV, rT, r, hr, hRread, fun x hx ↦ hRep x hx.2, hSmooth.mono ?_,
      fun x hx ↦ hRead x hx.1, fun x hx ↦ hInj x hx.1⟩
    residual_smooth := hsmooth.mono inter_subset_left, residual_derivative := hDer
    residual_physical := fun x hx ↦ hPhys x hx.2
    quotient_source := hs', zero_source := hx₀, quotient_zero := hCref, quotient_readout := ?_
    eval_center := hy, eval_zero := hEvalZero, eval_readout := fun x hx ↦ hEval x hx.2.1
    eval_derivative := hEvalD, eval_kernel_onto := hEvalOnto }⟩
  · rintro p ⟨⟨x, hx, hp⟩, hz, hv⟩
    exact ⟨⟨x, hx.1, hp⟩, hz, hv⟩
  · intro x hx
    have hxC : x ∈ C.source ∩ Ω := (Set.ext_iff.1 hs x).1 hx
    exact (hCrec x hxC.1).2

end JainFirst.NativeInterface.V2
