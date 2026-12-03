module

public import JainFirst.Floer.RoundDiscProductTrineEquatorSection
public import JainFirst.Floer.RoundDiscProductTrineEquatorNativeMarked
import all JainFirst.Floer.RoundDiscProductTrineEquatorSection
import all JainFirst.Floer.RoundDiscProductTrineEquatorNativeMarked
import all JainFirst.Floer.RoundDiscProductConstantClass
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Use one and the same actual completed native trine–equator section and
physical tube in the original normalized marked conformal quotient chart. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "Jₑ" => TiltedTorus.sphereStructure
local notation "Jₚ" => discProductStructure triangleProductStructure Jₑ
local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "m(" hq "," d "," a ")" =>
  roundDiscProductMap (RoundTrineDiscOffShellChart.map d) (roundDiscEquatorNativeMap hq a)
local notation "f(" hq "," i "," d ")" =>
  roundDiscProductResidual (roundTrineDiscAmbientResidual hq i (RoundTrineDiscOffShellChart.e d)) roundDiscEquatorNativeResidual
local notation "Β(" i "," a ")" => roundDiscProductConstantClass (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i)

/-- The actual normalized quotient chart is on the physical nonlinear zero set
in the very same native neighbourhood in which the full section is realized. -/
theorem exists_roundTrineEquatorPhysicalMarkedSection (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (a : Circle) :
    ∃ (d : RoundTrineDiscOffShellChart hq i g) (U core : Set W(i)),
      let σ := roundTrineEquatorNativeSlice hq i
      let f := f(hq,i,d)
      let m := m(hq,d,a)
      let Z := {x : σ.ker // f x.val = 0}
      ∃ (h₀ : f 0 = 0) (C : OpenPartialHomeomorph Z (DiscModuli Jₚ 1 Β(i,a))),
        IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
        TubularChartRealization (I := Iₚ) closedDisc μ (q : ℝ≥0∞) jet
          (ContinuousLinearMap.id ℝ _) (W(i)).subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
        ContDiffOn ℝ ∞ f U ∧ HasFDerivAt f (roundTrineEquatorNativeDerivative (q := q) i) 0 ∧
        (∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) Iₚ ∞ (m x) closedDisc ∧
          f x =ᵐ[μ] fun z ↦ roundDiscPhysicalResidual
            (m x) z (roundTrineEquatorNativeFrame hq i d a x z) Jₚ) ∧
        C.source = {x : Z | x.val.val ∈ U} ∧ (⟨0, h₀⟩ : Z) ∈ C.source ∧
        C ⟨0, h₀⟩ = Quotient.mk _
          (roundDiscMarkedConstantProduct triangleProductStructure Jₑ (roundDiscSphereEquatorPoint a)
            (trineDiagonalBasis i) (triangleRotatedReference i g) (roundDiscSphereEquatorPoint a)) ∧
        ∀ x ∈ C.source, x.val.val ∈ U ∧
          ∃ v : MarkedDisc Jₚ 1 Β(i,a),
            (v.mark 0 : ℂ) = 1 ∧ C x = Quotient.mk _ v ∧ EqOn v.map.val (m x.val.val) closedDisc := by
  obtain ⟨d, h₀, C, hC₀, hCref, hC⟩ := exists_roundTrineDiscEquatorNativeMarkedChart hq i g a
  obtain ⟨U, core, hU, hcore₀, hsub, hDense, _, _, hTube, hsmooth, _, hPhysical, hDer⟩ :=
    exists_roundTrineEquatorPhysicalSection hq i g d a
  let σ := roundTrineEquatorNativeSlice hq i
  let f := f(hq,i,d)
  let Z := {x : σ.ker // f x.val = 0}
  let coord : Z → W(i) := fun x ↦ x.val.val
  have h₁ : Topology.IsInducing (Subtype.val : σ.ker → W(i)) :=
    Topology.IsInducing.subtypeVal (t := (σ.ker : Set W(i)))
  have h₂ : Topology.IsInducing (Subtype.val : Z → σ.ker) :=
    Topology.IsInducing.subtypeVal (t := {x : σ.ker | f x.val = 0})
  have hInd : Topology.IsInducing coord := h₁.comp h₂
  obtain ⟨O, hO, hOpre⟩ := hInd.isOpen_iff.1 C.open_source
  have hO₀ : (0 : W(i)) ∈ O := by
    change (⟨0, h₀⟩ : Z) ∈ coord ⁻¹' O
    rw [hOpre]
    exact hC₀
  let U' := O ∩ U
  let core' := O ∩ core
  have hsub' : core' ⊆ U' := fun _ h ↦ ⟨h.1, hsub h.2⟩
  have hDense' : U' ⊆ closure core' := fun _ h ↦ hO.inter_closure ⟨h.1, hDense h.2⟩
  let Ω : Set Z := coord ⁻¹' U
  have hΩ : IsOpen Ω := hU.preimage hInd.continuous
  let Q := C.restr Ω
  have hSrc : Q.source = C.source ∩ Ω := OpenPartialHomeomorph.restr_source' C Ω hΩ
  have hSrc' : Q.source = coord ⁻¹' U' := by
    rw [hSrc, ← hOpre]
    rfl
  let x₀ : Z := ⟨0, h₀⟩
  have hQ₀ : x₀ ∈ Q.source := (Set.ext_iff.1 hSrc' x₀).2 ⟨hO₀, hsub hcore₀⟩
  obtain ⟨V, T, r, hr, hR, hCore, hT, hMap, hInj⟩ := hTube
  refine ⟨d, U', core', h₀, Q, hO.inter hU, ⟨hO₀, hcore₀⟩, hsub', hDense',
    ⟨V, T, r, hr, hR, fun x hx ↦ hCore x hx.2, hT.mono ?_,
      fun x hx ↦ hMap x hx.2, fun x hx ↦ hInj x hx.2⟩,
    hsmooth.mono inter_subset_right, hDer, fun x hx ↦ hPhysical x hx.2, hSrc', hQ₀, ?_, ?_⟩
  · rintro p ⟨⟨x, hx, hp⟩, hz, hv⟩
    exact ⟨⟨x, hx.2, hp⟩, hz, hv⟩
  · exact hCref
  · intro x hx
    change x ∈ Q.source at hx
    have hxU : x.val.val ∈ U' := (Set.ext_iff.1 hSrc' x).1 hx
    have hxC : x ∈ C.source ∩ Ω := (Set.ext_iff.1 hSrc x).1 hx
    exact ⟨hxU, hC x hxC.1⟩

end JainFirst.NativeInterface.V2
