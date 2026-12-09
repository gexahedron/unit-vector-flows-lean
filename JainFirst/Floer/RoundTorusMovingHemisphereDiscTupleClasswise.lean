module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTuplePhysical
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleChart
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleState
public import JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportChart
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.Disc
import all JainFirst.Floer.DiscPotential

/-! Read the checked native lower endpoint chart in the exact `globalEquators`
label, genuine nested sphere target, and existing intrinsic global chart.
This only transports a single disc chart, not a Floer strip or gluing datum. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineReindex
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 165000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "X" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => triangleModel
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "T" => cliffordTorus (Fin 3)
local notation "T₃" => globalEquators
local notation "B₀" => lowerBrane (0 : ℝ)
local notation "B₁" => trineArcBrane true
local notation "Jπ" => potentialProductStructure (Fin 3)
local notation "J₃" => triangleProductStructure
local notation "φ" => coordinateDiffeomorph
local notation "κ" => roundTorusMovingHemisphereDiscTupleCarrier
local notation "R" => roundTorusMovingHemisphereDiscTupleLinear
local notation "S" => roundTorusMovingHemisphereDiscTupleDomain (q := q)
local notation "QTarget" => roundTorusMovingHemisphereDiscTupleTarget (q := q)
local notation "P₃" => roundTorusMovingHemisphereDiscTuplePlanes
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Eπ" => (Fin 3 → F)
local notation "E₃" => (F × (F × F))
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) P

/-- The actual reindexed point in the literal global-equator pair. -/
@[expose] def roundTorusMovingHemisphereDiscTuplePoint (p : T) : T₃ :=
  ⟨φ p.val, (roundTorusMovingHemisphereDiscTuple_mem p.val).1 p.property⟩

private theorem closedDisc_ae : ∀ᵐ z ∂μ, z ∈ closedDisc := by
  have h : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  exact h.mono fun _ hz ↦ ball_subset_closedBall hz

/-- The exact endpoint clauses of the indexed class give the genuine chart
of its integral image in the prescribed-height product. -/
theorem roundTorusMovingHemisphereDiscTuple_classwise {α : DiscClass T} (p : T)
    (hSource : DiscEndpointClasswiseAcceptance (L := T) B₀ Jπ α p (q : ℝ≥0∞)) :
    DiscEndpointClasswiseAcceptance (L := T₃) B₁ J₃ (roundTorusMovingHemisphereDiscTupleClass α)
      (roundTorusMovingHemisphereDiscTuplePoint p) (q : ℝ≥0∞) := by
  let β := roundTorusMovingHemisphereDiscTupleClass α
  let hm := roundTorusMovingHemisphereDiscTuple_mem
  let hJ := roundTorusMovingHemisphereDiscTuple_pullback
  have hβ : roundDiscHamiltonianTransportClass φ hm α = β := rfl
  let H : DiscModuli Jπ 1 α ≃ₜ DiscModuli J₃ 1 β := roundDiscHamiltonianTransportMarkedHomeomorph φ hm hJ hβ
  have hSupport : (B₁).support = T₃ := trineArcBrane_support true
  refine ⟨hSupport, hSource.2.1, ?_⟩
  intro v
  let w := H.symm v.val
  have hw : DiscModuli.eval 0 w = p := by
    apply Subtype.ext
    apply (φ).injective
    have he := roundDiscHamiltonianTransportMarkedHomeomorph_eval φ hm hJ hβ (0 : Fin 1) w
    change (DiscModuli.eval 0 (H w)).val = φ (DiscModuli.eval 0 w).val at he
    rw [show H w = v.val from H.apply_symm_apply v.val] at he
    exact he.symm.trans (congrArg Subtype.val v.property)
  obtain ⟨u, hClass, hMark, P, U, core, m, b, f, slice, o₀, o₁, hU, hZero, hSub, hDense,
    hMap, hSmooth, hFZero, hTube, hPhys, hPlane, hVar, hBounds, hOrbit₀, hOrbit₁,
    hSlice₀, hSlice₁, hQ, hE⟩ := hSource.2.2 ⟨w, hw⟩
  let u' : MarkedDisc J₃ 1 β := roundDiscHamiltonianTransportMarked φ hm hJ hβ u
  let G := S P
  let U' : Set W(P₃ P) := G.symm ⁻¹' U
  let core' : Set W(P₃ P) := G.symm ⁻¹' core
  let m' : W(P₃ P) → ℂ → TrineProduct := fun x z ↦ φ (m (G.symm x) z)
  let b' (x : W(P₃ P)) (z : ℂ) : TangentSpace I₃ (m' x z) ≃L[ℝ] E₃ :=
    roundTorusMovingHemisphereDiscTupleFrame (b (G.symm x) z)
  let f' := roundTorusMovingHemisphereDiscTupleSection G QTarget f
  let slice' := roundTorusMovingHemisphereDiscTupleSlice G slice
  let K := roundTorusMovingHemisphereDiscTupleSliceInverse G slice
  have hGZero : G.symm (0 : W(P₃ P)) = 0 := G.symm.map_zero
  have hClass' : (Quotient.mk _ u' : DiscModuli J₃ 1 β) = v.val :=
    (roundDiscHamiltonianTransportMarkedHomeomorph_mk φ hm hJ hβ u).symm.trans
      ((congrArg H hClass).trans (H.apply_symm_apply v.val))
  have hU' : IsOpen U' := hU.preimage G.symm.continuous
  have hZero' : 0 ∈ core' := by change G.symm 0 ∈ core; simpa only [map_zero] using hZero
  have hDense' : U' ⊆ closure core' := by
    intro x hx
    rw [show closure core' = G.symm ⁻¹' closure core from (G.symm.toHomeomorph.preimage_closure core).symm]
    exact hDense hx
  have hMap' : m' 0 = u'.map.val.toFun := by
    funext z
    change φ (m (G.symm 0) z) = φ (u.map.val z)
    rw [map_zero]
    exact congrArg φ (congrFun hMap z)
  have hSmooth' : ContDiffOn ℝ ∞ f' U' :=
    (QTarget).toContinuousLinearMap.contDiff.comp_contDiffOn
      (hSmooth.comp G.symm.toContinuousLinearMap.contDiff.contDiffOn fun _ hx ↦ hx)
  have hFZero' : f' 0 = 0 := by
    change QTarget (f (G.symm 0)) = 0
    rw [map_zero, hFZero, map_zero]
  have hslice (o : W(P)) (c : ℝ × ℝ) (ho : slice o = c) : slice' (G o) = c := by
    change slice (G.symm (G o)) = c
    rw [G.symm_apply_apply, ho]
  refine ⟨u', hClass', hMark, P₃ P, U', core', m', b', f', slice', G o₀, G o₁, hU', hZero',
    (fun _ hx ↦ hSub hx), hDense', hMap', hSmooth', hFZero',
    roundTorusMovingHemisphereDiscTuple_tube P hTube, ?_, ?_, ?_, ?_, ?_, ?_,
    hslice _ _ hSlice₀, hslice _ _ hSlice₁, ?_, ?_⟩
  · intro x hx
    refine ⟨(φ).contMDiff.comp_contMDiffOn (hPhys (G.symm x) hx).1, ?_⟩
    filter_upwards [roundTorusMovingHemisphereDiscTupleTarget_ae (f (G.symm x)),
      (hPhys (G.symm x) hx).2, closedDisc_ae] with z h₁ h₂ hzd
    have hCR := roundTorusMovingHemisphereDiscTuple_cartesian
      (hPhys (G.symm x) hx).1 hzd (b (G.symm x) z)
    unfold roundDiscPhysicalResidual at hCR
    exact h₁.trans ((congrArg R h₂).trans hCR.symm)
  · intro x hx z hz v'
    exact roundTorusMovingHemisphereDiscTuple_frame_tangent
      (b (G.symm x) z) P z (hPlane (G.symm x) hx z hz) v'
  · intro x hx ξ v' hξ hv' z hz
    let line : ℝ → X := fun t ↦ m (G.symm x + t • G.symm v') z
    have hl : line 0 = m (G.symm x) z := by simp [line]
    have he : (fun t : ℝ ↦ m' (x + t • v') z) = φ ∘ line := by
      funext t
      simp only [m', line, Function.comp_apply, map_add, map_smul]
    rw [he]
    exact roundTorusMovingHemisphereDiscTuple_variation hl (b (G.symm x) z) (ξ z)
      (hVar (G.symm x) hx (((R).symm : E₃ → Eπ) ∘ ξ) (G.symm v')
        ((R).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hξ)
        (roundTorusMovingHemisphereDiscTuple_represented_symm P v' hξ hv') z hz)
  · obtain ⟨C, hC, hB⟩ := hBounds
    exact ⟨C, hC, fun x hx z hz ↦ roundTorusMovingHemisphereDiscTuple_frame_bounds
      (b (G.symm x) z) C (hB (G.symm x) hx z hz)⟩
  · let field (z : ℂ) : TangentSpace Iℂ z :=
      (tangentSpaceCastModel Iℂ z).symm (1 - z ^ 2)
    let targetJet (a : W(P)) := surfaceJet compactDiscNorm closedDisc (fun w ↦ roundTorusMovingHemisphereDiscTupleFrame (b a w)
      (mfderivWithin Iℂ I₃ (φ ∘ m a) closedDisc w (field w)))
    change _ =ᵐ[μ] targetJet (G.symm 0)
    rw [hGZero]
    have hJ₀ := roundTorusMovingHemisphereDiscTuple_sourceJet (hPhys 0 hZero).1 (b 0) field
    have hr := roundTorusMovingHemisphereDiscTuple_representedAny P o₀ hOrbit₀
    filter_upwards [hr, closedDisc_ae] with z h hz
    exact h.trans (hJ₀ hz).symm
  · let field (z : ℂ) : TangentSpace Iℂ z :=
      (tangentSpaceCastModel Iℂ z).symm (Complex.I * (1 - z) ^ 2)
    let targetJet (a : W(P)) := surfaceJet compactDiscNorm closedDisc (fun w ↦ roundTorusMovingHemisphereDiscTupleFrame (b a w)
      (mfderivWithin Iℂ I₃ (φ ∘ m a) closedDisc w (field w)))
    change _ =ᵐ[μ] targetJet (G.symm 0)
    rw [hGZero]
    have hJ₁ := roundTorusMovingHemisphereDiscTuple_sourceJet (hPhys 0 hZero).1 (b 0) field
    have hr := roundTorusMovingHemisphereDiscTuple_representedAny P o₁ hOrbit₁
    filter_upwards [hr, closedDisc_ae] with z h hz
    exact h.trans (hJ₁ hz).symm
  · obtain ⟨Q, hQsrc, huQ, hQread⟩ := hQ
    let Z := roundTorusMovingHemisphereDiscTupleZeroHomeomorph G QTarget f slice
    let Q₀ := Z.transOpenPartialHomeomorph Q
    let Q' := roundDiscHamiltonianTransportMarkedChart φ hm hJ hβ Q₀
    have hsrc : Q'.source = {x | x.val.val ∈ U'} := by
      rw [roundDiscHamiltonianTransportMarkedChart_source]
      ext x
      change Z x ∈ Q.source ↔ x.val.val ∈ U'
      rw [hQsrc]
      rfl
    let x := Z.symm (Q.symm (Quotient.mk _ u))
    have hZx : Z x = Q.symm (Quotient.mk _ u) := Z.apply_symm_apply _
    have hx : x ∈ Q'.source := by
      rw [roundDiscHamiltonianTransportMarkedChart_source]
      change Z x ∈ Q.source
      rw [hZx]
      exact Q.map_target huQ
    have ht := Q'.map_source hx
    have hx' : Q' x = Quotient.mk _ u' := by
      change H (Q (Z x)) = _
      rw [hZx, Q.right_inv huQ, roundDiscHamiltonianTransportMarkedHomeomorph_mk]
    rw [hx'] at ht
    refine ⟨Q', hsrc, ht, ?_⟩
    intro x' hx' hzero
    let w₀ := Z ⟨x', hzero⟩
    obtain ⟨v₀, hm₀, he₀, hc₀⟩ := hQread w₀.val hx' w₀.property
    obtain ⟨v₁, hm₁, hc₁, he₁⟩ := roundDiscHamiltonianTransportMarkedChart_apply φ hm hJ hβ
      Q₀ v₀ (congrArg Subtype.val hm₀) hc₀ he₀
    exact ⟨v₁, Subtype.ext hm₁, he₁, hc₁⟩
  · obtain ⟨y, eval, hy, hRead, hOperators⟩ := hE
    let r := roundTorusMovingHemisphereDiscTupleEvalLinear y
    let eval' : slice'.ker → (B₁).modelSpace := r ∘ eval ∘ K
    have hy' := (roundTorusMovingHemisphereDiscTuple_embedding y).trans (congrArg φ hy)
    refine ⟨κ y, eval', hy', ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, hsrc, hv⟩ := hRead (K x) hx
      refine ⟨κ z, (roundTorusMovingHemisphereDiscTuple_embedding z).trans (congrArg φ hz),
        roundTorusMovingHemisphereDiscTuple_extChartAt_mem hsrc, ?_⟩
      change r (eval (K x)) = _
      rw [hv]
      exact (roundTorusMovingHemisphereDiscTuple_centeredExtChartAt y z).symm
    · obtain ⟨hf, he, ho₀, ho₁, hF, hI, hSF, hSI, hS, hRank⟩ := hOperators
      have hd : Module.finrank ℝ (B₁).modelSpace = Module.finrank ℝ (B₀).modelSpace := by
        change Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1))
        simp [Module.finrank_pi_fintype]
      rw [hd]
      exact roundTorusMovingHemisphereDiscTuple_operators G QTarget f slice r eval
        (Module.finrank ℝ (B₀).modelSpace) o₀ o₁ hf he ho₀ ho₁ hF hI hSF hSI hS hRank

end JainFirst.NativeInterface.V2
