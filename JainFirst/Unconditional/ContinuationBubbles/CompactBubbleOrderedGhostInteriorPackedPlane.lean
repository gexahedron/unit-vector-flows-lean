module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorPhysicalChain
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonPackedRays

/-! For two true packed spheres, the actual parent width itself is a
cleared outer radius about the unchanged inner centre. Read the literal
filled parent and child at that scale on one original selection. -/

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

/-- The actual interior sphere-to-sphere edge yields the original neck
chain at the parent width. The true child and parent rays, positive
open-strip clearance and all occupied bands are constructed, rather
than given as hypotheses. -/
theorem compact_actual_sphere_to_nearest_packed_plane_interior_chain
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
    (hOuterPlane : (hActual.shapes.shape outer).edge = none)
    {z : ℂ}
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
  have hOuterDom : P.domain outer = univ := by
    simpa only [hOuterPlane,compactRootDomain] using (hActual.shapes.shape outer).domain_eq
  have hzDom : z ∈ P.domain outer := by rw [hOuterDom]; exact mem_univ _
  refine ⟨hzAttach,hzDom,?_⟩
  let idx (b : Bool) := if b then outer else inner
  obtain ⟨τ,χ,hτ,_,hχ,hSign⟩ := exists_common_native_plane_scale_orientation (ι := Bool)
    P.strict (fun b ↦ P.scale (idx b)) (fun b ↦ P.scale_nonzero (idx b))
  let P' := P.refineOriginal τ hτ
  let Q' := Q.refineOriginal τ hτ
  let R' := R.refineOriginal τ hτ
  let hActual' := hActual.refineOriginal hτ
  let s := a (level (Q'.root inner)) ∘ R'.select
  let ρ (n : ℕ) := |P'.scale outer n|
  have hr₀ : Tendsto (P'.scale outer) atTop (𝓝 0) := (hActual'.shapes.anchors.anchor outer).2
  have hAt' : Tendsto (fun n ↦ (P'.center inner n-P'.center outer n)/(P'.scale outer n:ℂ)) atTop (𝓝 z) :=
    hAt.comp hτ.tendsto_atTop
  have hRatio : Tendsto (fun n ↦ ρ n/P'.scale outer n) atTop (𝓝 (χ true)) := by
    apply tendsto_const_nhds.congr'
    have hSignOut : ∀ᶠ n in atTop, ρ n = χ true * P'.scale outer n := by
      change ∀ᶠ n in atTop, |P.scale outer (τ n)| = χ true * P.scale outer (τ n)
      simpa only [idx,ite_true] using hSign true
    filter_upwards [hSignOut,P'.scale_nonzero outer] with n hn hNZ
    rw [hn,mul_div_cancel_right₀ _ hNZ]
  have hNZ : χ true ≠ 0 := by rcases hχ true with h | h <;> simp [h]
  have hzI : z ∈ interior (P'.domain outer) := by
    rw [show P'.domain outer = P.domain outer from rfl,hOuterDom,interior_univ]
    exact mem_univ _
  obtain ⟨hPar,rParent,hrPar,hOut⟩ := packed_interior_parent_fractional_ray_to_filled_mark
    (Q'.terminal outer) (hActual'.maps outer) (P'.scale_nonzero outer) s hNZ hzI hAt' hRatio
  have hNear' := (immediateNativeAncestor_refineOriginal_iff P hτ inner outer).2 hNear
  obtain ⟨C,_,hDist⟩ := nativeAffineParent_eventual_distance hNear'.1 (P'.scale_nonzero outer)
  have hClearance := ((hActual.shapes.shape outer).refine hτ).planeClearance hOuterPlane
  have hClear : ∀ᶠ n in atTop, ball (P'.center inner n-(s n:ℂ)) (ρ n) ⊆ OpenC := by
    filter_upwards [hDist,P'.scale_nonzero outer,hClearance.1.eventually_ge_atTop (C+2),
      hClearance.2.eventually_ge_atTop (C+2)] with n hDistance hNonzero hBelow hAbove
    have hρn : 0 < ρ n := abs_pos.2 hNonzero
    have hB := (le_div_iff₀ hρn).1 hBelow
    have hA := (le_div_iff₀ hρn).1 hAbove
    change (C+2)*ρ n ≤ (P'.center outer n).im at hB
    change (C+2)*ρ n ≤ 1 - (P'.center outer n).im at hA
    intro q hq
    have hqD : ‖q - (P'.center inner n-(s n:ℂ))‖ < ρ n := by
      simpa only [mem_ball,dist_eq_norm] using hq
    have hqI : |q.im-(P'.center inner n).im| < ρ n := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
        (Complex.abs_im_le_norm (q-(P'.center inner n-(s n:ℂ)))).trans_lt hqD
    have hIO : |(P'.center inner n).im-(P'.center outer n).im| ≤ C*ρ n := by
      rw [dist_eq_norm] at hDistance
      exact (Complex.abs_im_le_norm (P'.center inner n-P'.center outer n)).trans hDistance
    obtain ⟨hL,hU⟩ := abs_lt.1 hqI
    obtain ⟨hV,hW⟩ := abs_le.1 hIO
    change q.im ∈ Ioo (0:ℝ) 1
    exact ⟨by linarith only [hL,hV,hB,hρn,add_mul C 2 (ρ n)],
      by linarith only [hU,hW,hA,hρn,add_mul C 2 (ρ n)]⟩
  have hPlaneDom : P'.domain inner = univ := by
    change P.domain inner = univ
    simpa only [hPlane,compactRootDomain] using (hActual.shapes.shape inner).domain_eq
  have hChild (S : Set ℂ) (hS : S = univ)
      (T : FrozenPayloadOnChart (D' (Q'.root inner)) (p (Q'.root inner)) L₀ L₁ univ (P'.map inner) S)
      (hRead : NativePhysicalAffineMapReadback u P'.subsequence (P'.center inner)
        (P'.scale inner) (P'.map inner) S (P'.attachment inner)) :
      Tendsto (fun t : ℝ ↦ P'.map inner ((χ false*t:ℝ):ℂ)) atTop (𝓝 T.payload.attachmentValue) ∧
      ∃ rChild : ℝ, ∀ t ≥ rChild,
        Tendsto (fun n ↦ selectedBubbleWindowMap u P'.subsequence s n
          (L (P'.center inner n-(s n:ℂ)+((|P'.scale inner n| * t:ℝ):ℂ))))
          atTop (𝓝 (P'.map inner ((χ false*t:ℝ):ℂ))) := by
    subst S
    exact packed_interior_child_abs_ray_to_infinity T hRead s (hχ false) (by
      change ∀ᶠ n in atTop, |P.scale inner (τ n)| = χ false * P.scale inner (τ n)
      simpa only [idx,Bool.false_eq_true,ite_false] using hSign false)
  obtain ⟨hChildT,rChild,hIn⟩ := hChild _ hPlaneDom (Q'.terminal inner) (hActual'.maps inner)
  have hρ : ∀ᶠ n in atTop,0 < ρ n := (P'.scale_nonzero outer).mono fun _ hn ↦ abs_pos.2 hn
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by simpa only [ρ,abs_zero] using hr₀.abs
  have hSep : RadialBelow (fun n ↦ |P'.scale inner n|) ρ := by
    change Tendsto (fun n ↦ |P.scale inner (τ n)| / |P.scale outer (τ n)|) atTop (𝓝 0)
    simpa only [Function.comp_apply,abs_zero,abs_div] using (hSmall₀.comp hτ.tendsto_atTop).abs
  have hHierarchy :
      (¬ ∃ j, NativeAffineParent P'.center P'.scale P'.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P' inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, ρ n ≤ U * |P'.scale j n| :=
    Or.inr ⟨outer,hNear',1,Eventually.of_forall fun _ ↦ by exact le_of_eq (one_mul _).symm⟩
  obtain ⟨sel,hSel,hOriginal,hChain⟩ := compact_actual_maximal_interior_physical_neck_chain
    g Q' R' hMax hActual' hCut hNeg hPos inner hρ hρ₀ hSep hHierarchy hClear
    (hτ.tendsto_atTop.eventually hData) (hτ.tendsto_atTop.eventually hB)
    hPar hChildT hrPar hOut hIn
  exact ⟨τ ∘ sel,hτ.comp hSel,hOriginal,hChain⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_sphere_to_nearest_packed_plane_interior_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_sphere_to_nearest_packed_plane_interior_chain
