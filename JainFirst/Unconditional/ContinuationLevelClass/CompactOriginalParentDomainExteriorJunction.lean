module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAllChildExteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalParentJunctionCertificate
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalParentDomainExteriorJunction
import all JainFirst.StripCompactnessRescaling

/-! The actual compact parent exterior certificate.
A convergent probe in the original native parent domain lies eventually
in the physical strip by the existing shape theorem, including at a
recorded attachment point. The literal affine inverse recovers the
same parent coordinate. Thus the all-child limit constructs the exact
certificate consumed by finite cut-state restoration. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E]
local notation "Ω" => sphereProductForm (Dart E)
local notation "L" => Complex.equivRealProdCLM

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (A : CompactActualForestPacking W)

/-- One strict original clock supplies the complete parent-domain
junction certificate for the same actual compact packing and forest.
All physical containment and nearest-child selection are internal. -/
theorem CompactActualForestPacking.exists_common_parent_domain_exterior_junction_clock
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest A.packing roots)
    (hNearest : NativeForestNearestRows forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (A.packing.subsequence ∘ sel) ∧
      A.ParentExteriorJunctions forest sel := by
  obtain ⟨sel,hSel,hOriginal,hPhysical⟩ :=
    CompactActualForestPacking.exists_common_all_child_exterior_junction_clock
      F b W A hL hU hB forest hNearest
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro parent q hRepresented τ hτ z rad hLimit hDomain hRad hSlow
  dsimp only
  intro hOutside
  let σ := sel ∘ τ
  have hσ : StrictMono σ := hSel.comp hτ
  let physical (n : ℕ) := planeRescale (A.packing.center parent (σ n))
    (A.packing.scale parent (σ n)) (z n)
  have hNonzero := hσ.tendsto_atTop.eventually (A.packing.scale_nonzero parent)
  have hStrip :=
    ((A.actual.shapes.shape parent).refine hσ).eventually_affine_moving_probe_mem_strip
      hNonzero ((A.actual.shapes.anchors.anchor parent).2.comp hσ.tendsto_atTop)
      hDomain hLimit
  have hClosed : ∀ᶠ n in atTop,L (physical n) ∈ Floer.closedStrip := by
    filter_upwards [hStrip] with n hn
    exact hn
  have hCoordinate : Tendsto (fun n ↦
      (physical n-A.packing.center parent (σ n))/(A.packing.scale parent (σ n):ℂ))
      atTop (𝓝 q) := by
    refine hLimit.congr' ?_
    filter_upwards [hNonzero] with n hn
    have hc : (A.packing.scale parent (σ n):ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [physical,planeRescale,add_sub_cancel_left,Complex.real_smul]
    exact (mul_div_cancel_left₀ (z n) hc).symm
  exact hPhysical parent q hRepresented τ hτ physical rad
    hRad hSlow hCoordinate hClosed hOutside

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_common_parent_domain_exterior_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_common_parent_domain_exterior_junction_clock
