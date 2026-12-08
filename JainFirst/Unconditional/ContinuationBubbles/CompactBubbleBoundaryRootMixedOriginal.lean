module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedEndpoints
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedNativeMatch

/-! Actual fixed compact member: match an original planar root at a true
physical boundary site to its own filled original level. The actual
clearance and all finitely many occupied radial bands are respected;
there is no assumed clean full annulus nor replacement root datum. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StripCompactness StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ δ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem compact_original_boundary_sphere_root_match
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hPlane : (oldActual.shapes.shape inner).edge = none)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hEdge : (p (Q.root inner)).2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {δw : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) δw univ Z v)
    (hpZ : p (Q.root inner) ∈ Z)
    (hFilled : NativePunctureRemovalOutcome (D' (Q.root inner)) (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w)
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    (Q.terminal inner).payload.attachmentValue = w (p (Q.root inner)) := by
  obtain ⟨τ,d,ρ,hτ,_,hd,hρ,hd₀,hρ₀,_,_,hεD,hDρ,hD,_,_,_,hTrace,hOut,child,R₀,hChild,hIn⟩ :=
    compact_boundary_root_mixed_native_endpoints Q R oldActual inner top hPlane hEdge hWin hpZ hFilled
  let Qt := Q.refineOriginal τ hτ
  let Rt := R.refineOriginal τ hτ
  let ht := hτ.tendsto_atTop
  have hRoot' : ¬∃ j, NativeAffineParent (fun j ↦ P.center j ∘ τ) (fun j ↦ P.scale j ∘ τ)
      P.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  have he : ∀ᶠ n in atTop, (actualPackedBoundaryWidth (P.scale inner) ∘ τ) n = |P.scale inner (τ n)| :=
    (ht.eventually (P.scale_nonzero inner)).mono fun n hn ↦ by
      simp only [Function.comp_apply,actualPackedBoundaryWidth,ite_eq_right hn]
  have hD' : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (P.center inner (τ n)) := by
    filter_upwards [hD] with n hn
    cases top <;> simpa [cylindricalSphereClearance] using hn
  exact compact_boundary_root_mixed_native_marks_equal g Qt Rt hMax
    (oldActual.refineOriginal hτ) inner top hL hU hCut hNeg hPos hEdge (ht.eventually hData)
    (ht.eventually hB) hd hρ hd₀ hρ₀ hεD hDρ (.inl hRoot') he hD' hTrace tendsto_const_nhds hChild hIn hOut

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_boundary_sphere_root_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_boundary_sphere_root_match
