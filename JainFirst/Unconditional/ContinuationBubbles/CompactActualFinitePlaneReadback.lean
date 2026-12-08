module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalSelected
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalFilled
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionData

/-! Compact finite-exception plane readback. The original selected
graph jets are preserved off the genuine punctures after filling. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness ContinuationCentralSmallEnergy StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "I" => sphereProductModel (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "aff" => StableExtraction.planeRescale

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- Read exact original maps and canonical jets on every good compact
window of the selected compact plane, including finite holes in the
comparable neck. The filled map only has to equal the raw graph
projection away from the finite missing coordinates. -/
theorem compact_actual_finite_plane_of_graph_jets
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (c : ℕ → ℂ) (d : ℕ → ℝ) (F : Finset ℂ)
    {W : Type} [UniformSpace W] {e : R2 × X → W} (he : IsEmbedding e)
    {Γ : ℂ → R2 × X} {v : ℂ → X}
    (hTest : NativeTrimmedFootprintReadback u σ (fun n ↦ (a n : ℂ)+c n) d v univ F)
    (hEq : EqOn (Prod.snd ∘ Γ) v (F : Set ℂ)ᶜ)
    (hΓ : ContMDiffOn IC IG ∞ Γ (F : Set ℂ)ᶜ)
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ compactSelectedPhysicalGraph u σ a n ∘ aff (c n) (d n))
      (e ∘ Γ) atTop (F : Set ℂ)ᶜ)
    (hJets : ∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k
        (extChartAt IG p ∘ compactSelectedPhysicalGraph u σ a n ∘ aff (c n) (d n)))
      (iteratedFDeriv ℝ k (extChartAt IG p ∘ Γ)) atTop
      ((F : Set ℂ)ᶜ ∩ Γ ⁻¹' (extChartAt IG p).source)) :
    NativePhysicalAffineMapReadback u σ (fun n ↦ (a n : ℂ)+c n) d v univ F := by
  let G := Diffeomorph.refl IG (R2 × X) ∞
  have hGraph (n) : selectedWindowGaugedComplexGraph G u σ a n =
      compactSelectedPhysicalGraph u σ a n := rfl
  have hGMap : Prod.snd ∘ G ∘ Γ = Prod.snd ∘ Γ := rfl
  have hArea : EqOn (boundaryAreaDensity Ω v univ)
      (boundaryAreaDensity Ω (Prod.snd ∘ Γ) univ) (F : Set ℂ)ᶜ := by
    intro z hz
    have hLocal : (Prod.snd ∘ Γ) =ᶠ[𝓝 z] v :=
      eventually_of_mem (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hz) hEq
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_univ]
    let df (f : ℂ → X) := mfderiv IC I f z
    have hD : df (Prod.snd ∘ Γ) = df v := hLocal.mfderiv_eq
    have hPair : (v z,df v) = ((Prod.snd ∘ Γ) z,df (Prod.snd ∘ Γ)) :=
      Prod.ext hLocal.eq_of_nhds.symm hD.symm
    exact congrArg (fun x : X × (ℂ →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ↦
      (Ω).eval₂ x.1 (x.2 1) (x.2 Complex.I)) hPair
  have hTest' : NativeTrimmedFootprintReadback u σ (fun n ↦ (a n : ℂ)+c n) d
      (Prod.snd ∘ Γ) univ F := by
    intro B hB hBF
    obtain ⟨hS,hAreaLim⟩ := hTest B hB hBF
    exact ⟨hS,(setIntegral_congr_fun hB.measurableSet
      (fun z hz ↦ hArea ((hBF hz).2))) ▸ hAreaLim⟩
  have hTest'' : NativeTrimmedFootprintReadback u σ
      (fun n ↦ compactRootPhysicalCenter none (a n) (c n))
      (fun n ↦ compactRootSignedScale none (d n))
      (Prod.snd ∘ G ∘ Γ) (compactRootDomain none) F := by
    simpa only [hGMap,compactRootDomain,compactRootPhysicalCenter,compactRootLocalAnchor,
      compactRootSignedScale,reduceCtorEq,ite_false] using hTest'
  have h := native_selected_chart_actual_map_readback G he u σ a c d none F (Γ := Γ) hTest''
    (by simpa only [compactRootDomain,← compl_eq_univ_sdiff] using hΓ)
    (by simpa only [hGraph,compactRootDomain,compactRootLocalAnchor,compactRootSignedScale,
      reduceCtorEq,ite_false,← compl_eq_univ_sdiff] using hVal)
    (fun q k ↦ by simpa only [hGraph,compactRootDomain,compactRootLocalAnchor,compactRootSignedScale,
      reduceCtorEq,ite_false,← compl_eq_univ_sdiff,iteratedFDerivWithin_univ] using hJets q k)
  have hRaw :
      NativePhysicalAffineMapReadback u σ (fun n ↦ (a n : ℂ)+c n) d
        (Prod.snd ∘ Γ) univ F := by
    simpa only [hGMap,compactRootDomain,compactRootPhysicalCenter,compactRootLocalAnchor,
      compactRootSignedScale,reduceCtorEq,ite_false] using h
  exact hRaw.congr_limit (fun z hz ↦ hEq hz.2)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_finite_plane_of_graph_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_finite_plane_of_graph_jets
