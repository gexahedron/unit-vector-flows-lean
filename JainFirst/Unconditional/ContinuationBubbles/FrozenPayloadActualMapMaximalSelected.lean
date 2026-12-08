module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalReadback
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingGeometry
import all JainFirst.StableExtraction3PlaneRescaling
import all JainFirst.StripCompactnessRescaling
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Convert the actual selected plane or signed closed half-plane
graph limit, at its original shift and normalized scale, to the
literal physical-map convergence certificate. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StableExtraction ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [FiniteDimensional ℝ E]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [UniformSpace W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ,R2) I

/-- The unchanged selected physical graph readout, along the actual
signed chart, gives all native physical jets. Original compact test
containment is used only to ensure smooth geometry on the good windows. -/
theorem native_selected_chart_actual_map_readback
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e : R2 × M → W} (he : IsEmbedding e)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (c : ℕ → ℂ) (ε : ℕ → ℝ) (edge : Option Bool) (Z : Finset ℂ)
    {Γ : ℂ → R2 × M} :
    let S := compactRootDomain edge
    let A (n : ℕ) := planeRescale (compactRootLocalAnchor edge (c n)) (compactRootSignedScale edge (ε n))
    let cp (n : ℕ) := compactRootPhysicalCenter edge (a n) (c n)
    let rp (n : ℕ) := compactRootSignedScale edge (ε n)
    let g (n : ℕ) := selectedWindowGaugedComplexGraph G u σ a n ∘ A n
    let v := Prod.snd ∘ G ∘ Γ
    NativeTrimmedFootprintReadback u σ cp rp v S Z →
    ContMDiffOn Ic Ig ∞ Γ (S \ (Z : Set ℂ)) →
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ g n) (e ∘ Γ) atTop (S \ (Z : Set ℂ)) →
    (∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Ig p ∘ g n) S)
      (iteratedFDerivWithin ℝ k (extChartAt Ig p ∘ Γ) S) atTop
      ((S \ (Z : Set ℂ)) ∩ Γ ⁻¹' (extChartAt Ig p).source)) →
    NativePhysicalAffineMapReadback u σ cp rp v S Z := by
  dsimp only
  let S := compactRootDomain edge
  let V := S \ (Z : Set ℂ)
  let A (n : ℕ) := planeRescale (compactRootLocalAnchor edge (c n)) (compactRootSignedScale edge (ε n))
  let cp (n : ℕ) := compactRootPhysicalCenter edge (a n) (c n)
  let rp (n : ℕ) := compactRootSignedScale edge (ε n)
  let g (n : ℕ) := selectedWindowGaugedComplexGraph G u σ a n ∘ A n
  let read : R2 × M → M := Prod.snd ∘ G
  intro hTest hΓ hVal hJets
  have hS : IsClosed S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) := by
    cases edge with
    | none => exact ⟨isClosed_univ,convex_univ,uniqueDiffOn_univ,by simp [S,compactRootDomain]⟩
    | some top =>
      refine ⟨isClosed_le continuous_const continuous_im,convex_halfSpace_im_ge 0,
        uniqueDiffOn_setOfPred_le_im 0,?_⟩
      simpa only [S,compactRootDomain,boundaryHalfPlane,univ_inter] using
        subset_closure_interior_inter_setOf_im_nonneg isOpen_univ
  have hAff (n : ℕ) (z : ℂ) : planeRescale (cp n) (rp n) z = (a n : ℂ) + A n z := by
    simp only [cp,rp,A,compactRootPhysicalCenter,planeRescale,add_assoc]
  have hMap (n : ℕ) (z : ℂ) : (read ∘ g n) z = nativeOriginalPhysicalAffineMap u σ cp rp n z := by
    change (G (selectedWindowGaugedComplexGraph G u σ a n (A n z))).2 =
      stripMap (u (σ n)).map (L (planeRescale (cp n) (rp n) z))
    rw [selectedWindowGaugedComplexGraph_recover,hAff,map_add]
    simp [Complex.equivRealProdCLM_apply, add_comm]
  have hSmooth (x : ℂ) (hx : x ∈ V) : ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ContMDiffOn Ic Ig ∞ (g n) (S ∩ ball x R) := by
    obtain ⟨R,hR,hZ⟩ := Metric.mem_nhds_iff.1
      (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hx.2)
    let B := S ∩ closedBall x (R/2)
    have hB : IsCompact B := (isCompact_closedBall _ _).of_isClosed_subset
      (hS.1.inter isClosed_closedBall) inter_subset_right
    have hBS : B ⊆ V := fun z hz ↦ ⟨hz.1,hZ (closedBall_subset_ball (half_lt_self hR) hz.2)⟩
    refine ⟨R/2,half_pos hR,?_⟩
    filter_upwards [(hTest B hB hBS).1] with n hn
    have hAC : ContMDiff Ic Ic ∞ (A n) := (contDiff_planeRescale _ _).contMDiff
    apply (selectedWindowGaugedComplexGraph_smooth G u σ a n).comp hAC.contMDiffOn
    intro z hz
    have hIn := hn (show L (planeRescale (cp n) (rp n) z) ∈ physicalBubbleFootprint (cp n) (rp n) B from
      ⟨_,⟨z,⟨hz.1,ball_subset_closedBall hz.2⟩,rfl⟩,rfl⟩)
    change (planeRescale (cp n) (rp n) z).im ∈ Icc 0 1 at hIn
    rw [hAff,Complex.add_im,Complex.ofReal_im,zero_add] at hIn
    exact hIn
  have hRead : ContMDiff Ig I ∞ read := contMDiff_snd.comp G.contMDiff
  exact nativePhysicalAffineMapReadback_of_graph_jets hRead he hS.1 hS.2.1 hS.2.2.1 hS.2.2.2
    hSmooth hΓ hVal hJets (fun x _ ↦ ⟨1,zero_lt_one,Eventually.of_forall fun n z _ ↦ hMap n z⟩)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_selected_chart_actual_map_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_selected_chart_actual_map_readback
