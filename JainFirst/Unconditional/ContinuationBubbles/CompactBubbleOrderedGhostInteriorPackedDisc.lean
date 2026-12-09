module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorPhysicalChain
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonPackedRays

/-! A true compact sphere attaching at positive normalized height of
its literal nearest packed disc. The disc supplies the actual cleared
outer radius and filled parent ray; the sphere supplies its own
signed child ray and existing mark at infinity. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- The actual positive-height sphere-to-disc edge yields an original
physical neck chain between the existing sphere mark and the filled
disc at the actual attaching coordinate. This covers either signed
disc and has no separate assumptions for ray convergence, width
clearance, intervening ghost lenses, or empty-gap pressure. -/
theorem compact_actual_sphere_to_nearest_packed_disc_interior_chain
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner outer : Fin N) (hNear : immediateNativeAncestor P inner outer)
    (hPlane : (hActual.shapes.shape inner).edge = none)
    {top : Bool} (hDisc : (hActual.shapes.shape outer).edge = some top)
    {z : ℂ} (hz : 0 < z.im)
    (hAt : Tendsto (fun n ↦ (P.center inner n-P.center outer n)/(P.scale outer n:ℂ)) atTop (𝓝 z))
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    z ∈ P.attachment outer ∧ z ∈ P.domain outer ∧
      ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
        Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel)
          (Q.terminal inner).payload.attachmentValue (P.map outer z)) := by
  obtain ⟨z₀,hz₀,hAt₀,hSmall₀⟩ := hNear.1
  have hzAttach : z ∈ P.attachment outer := (native_attachment_coordinate_unique P hAt₀ hAt) ▸ hz₀
  have hDiscDom : P.domain outer = boundaryHalfPlane := by
    simpa only [hDisc,compactRootDomain] using (hActual.shapes.shape outer).domain_eq
  have hzDom : z ∈ P.domain outer := by
    rw [hDiscDom]
    exact hz.le
  refine ⟨hzAttach,hzDom,?_⟩
  obtain ⟨τ,χ,hτ,_,hχ,hSign⟩ := exists_common_native_plane_scale_orientation (ι := Unit)
    P.strict (fun _ ↦ P.scale inner) (fun _ ↦ P.scale_nonzero inner)
  let P' := P.refineOriginal τ hτ
  let Q' := Q.refineOriginal τ hτ
  let R' := R.refineOriginal τ hτ
  let hActual' := hActual.refineOriginal hτ
  let s := a (level (Q'.root inner)) ∘ R'.select
  let b := z.im/4
  let ρ (n : ℕ) := b*|P'.scale outer n|
  have hb : 0 < b := div_pos hz (by norm_num)
  have hbH : b ≤ z.im/2 := by dsimp [b]; linarith
  have hr₀ : Tendsto (P'.scale outer) atTop (𝓝 0) := (hActual'.shapes.anchors.anchor outer).2
  have hAt' : Tendsto (fun n ↦ (P'.center inner n-P'.center outer n)/(P'.scale outer n:ℂ)) atTop (𝓝 z) :=
    hAt.comp hτ.tendsto_atTop
  obtain ⟨hClear,hPar,rParent,hrPar,hOut⟩ := packed_interior_parent_disc_fixed_fraction_readback
    (Q'.terminal outer) (hActual'.maps outer) ((hActual.shapes.shape outer).refine hτ)
    hDisc hr₀ s hz hAt' hb hbH
  have hPlaneDom : P'.domain inner = univ :=
    show P.domain inner = univ from by
      simpa only [hPlane,compactRootDomain] using (hActual.shapes.shape inner).domain_eq
  have hChild (S : Set ℂ) (hS : S = univ)
      (T : FrozenPayloadOnChart (D' (Q'.root inner)) (p (Q'.root inner)) L₀ L₁ univ (P'.map inner) S)
      (hRead : NativePhysicalAffineMapReadback u P'.subsequence (P'.center inner)
        (P'.scale inner) (P'.map inner) S (P'.attachment inner)) :
      Tendsto (fun t : ℝ ↦ P'.map inner ((χ ()*t:ℝ):ℂ)) atTop (𝓝 T.payload.attachmentValue) ∧
      ∃ rChild : ℝ, ∀ t ≥ rChild,
        Tendsto (fun n ↦ selectedBubbleWindowMap u P'.subsequence s n
          (L (P'.center inner n-(s n:ℂ)+((|P'.scale inner n| * t:ℝ):ℂ))))
          atTop (𝓝 (P'.map inner ((χ ()*t:ℝ):ℂ))) := by
    subst S
    exact packed_interior_child_abs_ray_to_infinity T hRead s (hχ ()) (hSign ())
  obtain ⟨hChildT,rChild,hIn⟩ := hChild _ hPlaneDom (Q'.terminal inner) (hActual'.maps inner)
  have hρ : ∀ᶠ n in atTop,0 < ρ n := (P'.scale_nonzero outer).mono
    fun _ hn ↦ mul_pos hb (abs_pos.2 hn)
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by simpa only [ρ,abs_zero,mul_zero] using hr₀.abs.const_mul b
  have hA : Tendsto (fun n ↦ |P'.scale inner n/P'.scale outer n|) atTop (𝓝 0) :=
    show Tendsto (fun n ↦ |P.scale inner (τ n)/P.scale outer (τ n)|) atTop (𝓝 0) from by
      simpa only [abs_zero,Function.comp_apply] using (hSmall₀.comp hτ.tendsto_atTop).abs
  have hSep : RadialBelow (fun n ↦ |P'.scale inner n|) ρ := by
    have h := hA.div_const b
    rw [zero_div] at h
    refine h.congr fun n ↦ ?_
    change |P'.scale inner n/P'.scale outer n|/b = |P'.scale inner n|/(b*|P'.scale outer n|)
    rw [abs_div,div_div,mul_comm (|P'.scale outer n|) b]
  have hHierarchy :
      (¬ ∃ j, NativeAffineParent P'.center P'.scale P'.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P' inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, ρ n ≤ U * |P'.scale j n| :=
    Or.inr ⟨outer,(immediateNativeAncestor_refineOriginal_iff P hτ inner outer).2 hNear,
      b,Eventually.of_forall fun _ ↦ le_rfl⟩
  obtain ⟨sel,hSel,hOriginal,hChain⟩ := compact_actual_maximal_interior_physical_neck_chain
    g Q' R' hMax hActual' hCut hNeg hPos inner hρ hρ₀ hSep hHierarchy hClear
    (hτ.tendsto_atTop.eventually hData) (hτ.tendsto_atTop.eventually hB)
    hPar hChildT hrPar hOut hIn
  exact ⟨τ ∘ sel,hτ.comp hSel,hOriginal,hChain⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_sphere_to_nearest_packed_disc_interior_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_sphere_to_nearest_packed_disc_interior_chain
