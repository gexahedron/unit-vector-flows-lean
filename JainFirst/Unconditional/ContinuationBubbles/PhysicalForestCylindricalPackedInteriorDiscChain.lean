module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedInteriorDiscRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrderedChain

/-! The exact ordered original physical chain for positive-height
sphere-to-disc attachments. The parent cap is the already selected
disc's literal width, not a geometric or analytic callback. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "IR" => 𝓘(ℝ,R2)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {δ₀ δ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {P : PhysicalAffinePacking u δ N} {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

theorem physical_packed_interior_disc_ordered_chain_of_native_clean_mass
    (hω : form.IsSymplectic)
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (inner outer : Fin N) (hNear : immediateNativeAncestor P inner outer)
    (hPlane : (hActual.shapes.shape inner).edge = none)
    {top : Bool} (hDisc : (hActual.shapes.shape outer).edge = some top) {z : ℂ} (hz : 0 < z.im)
    (hAt : Tendsto (fun n ↦ (P.center inner n-P.center outer n)/(P.scale outer n:ℂ)) atTop (𝓝 z))
    (hK : IsCompact (K (Q.root inner))) {G : Gauge}
    (hData : SelectedBubbleGraphInput hω.isNondegenerate (D' (Q.root inner)) G u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K (Q.root inner)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n)
      closedStrip (K (Q.root inner)))
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    (hMass : NativePackedPlaneFixedCleanMass P (a (level (Q.root inner)) ∘ R.select) inner) :
    z ∈ P.attachment outer ∧ z ∈ P.domain outer ∧
      ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
        Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel)
          (Q.terminal inner).payload.attachmentValue (P.map outer z)) := by
  obtain ⟨_hRoot,hzA,hzD,τ,hτ,_,hρ,hρ₀,hRatio,hClear,⟨hRays⟩⟩ :=
    physical_cylindrical_nearest_packed_interior_disc_native_rays Q R hActual hOrder hUnique inner outer
      hNear hPlane hDisc hz hAt
  refine ⟨hzA,hzD,?_⟩
  let Pτ := P.refineOriginal τ hτ
  let a₀ := a (level (Q.root inner)) ∘ R.select
  let ρ (n : ℕ) := (z.im/4)*|Pτ.scale outer n|
  have hc : Tendsto (fun n ↦ Pτ.center inner n-((a₀ ∘ τ) n:ℂ)) atTop (𝓝 (LInv (p (Q.root inner)))) :=
    (hActual.shapes.anchors.anchor inner).1.comp hτ.tendsto_atTop
  have hε₀ : Tendsto (fun n ↦ |Pτ.scale inner n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using ((hActual.refineOriginal hτ).shapes.anchors.anchor inner).2.abs
  have hHier :
      (¬ ∃ j, NativeAffineParent Pτ.center Pτ.scale Pτ.attachment inner j) ∨
      ∃ j, immediateNativeAncestor Pτ inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,ρ n ≤ U * |Pτ.scale j n| :=
    Or.inr ⟨outer,(immediateNativeAncestor_refineOriginal_iff P hτ inner outer).2 hNear,
      z.im/4,Eventually.of_forall fun _ ↦ le_rfl⟩
  obtain ⟨sel,hSel,hOrig,hChain⟩ := physical_packed_plane_ordered_chain_of_native_clean_mass
    hω (D' (Q.root inner)) Pτ (a₀ ∘ τ) inner (hMass.refine hτ) hK
    (hData.refineOriginalForPackedPlane hτ) (fun n ↦ hConf (τ n))
    he hei hc hρ hε₀ hρ₀ hRatio hHier hClear hRays
  exact ⟨τ ∘ sel,hτ.comp hSel,hOrig,hChain⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_packed_interior_disc_ordered_chain_of_native_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_packed_interior_disc_ordered_chain_of_native_clean_mass
