module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingCommon
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingAssemble

/-! The actual selected cylindrical roots, on their common original
strict refinement, form an initial physical affine packing. No
descendants, residual exhaustion or parent attachment are asserted. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 950000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

/-- The central root set occupies the exact zero slot of the chosen
ordering; all other slots keep their actual selected signed finite set. -/
def orderedRootPunctures
    {N : ℕ} (zero : Fin (N + 1)) (Zc : Finset R2)
    (Z : {j : Fin (N + 1) // j ≠ zero} → Finset R2) (j : Fin (N + 1)) : Finset R2 :=
  if h : j = zero then Zc else Z ⟨j,h⟩

def orderedRootAreaCaps
    {N : ℕ} (zero : Fin (N + 1))
    (C₀ : R2 → ℝ) (C₁ : {j : Fin (N + 1) // j ≠ zero} → R2 → ℝ)
    (j : Fin (N + 1)) (q : R2) : ℝ :=
  if h : j = zero then C₀ q else C₁ ⟨j,h⟩ q

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))





/-- All genuine roots of the actual cylindrical retained selection form
one original affine packing, with each native area paid by its own
specified original physical neighborhood. Every compact test integral
converges on that packing's original maps and literal shifted chart. -/
theorem retained_cylindrical_initial_root_packing
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F)
    {δc δe B χ : ℝ} {Zc : Finset R2} {vc : R2 → Target}
    (hCentral : NativeSelectedBubbleWindows u S.subsequence (fun _ ↦ 0) δc Bret Zc vc)
    (sgn : {j : Fin (N + 1) // j ≠ S.zeroIndex} → Bool)
    (Z : {j : Fin (N + 1) // j ≠ S.zeroIndex} → Finset R2)
    (v : {j : Fin (N + 1) // j ≠ S.zeroIndex} → ℂ → Target)
    (Qw : {j : Fin (N + 1) // j ≠ S.zeroIndex} → Set R2)
    (Rw : {j : Fin (N + 1) // j ≠ S.zeroIndex} → ℝ)
    (hSigned : ∀ j, NativeEscapingProfile Aret
      (Lret (if sgn j then chordFinish else chordStart)) Uret Bret
        u S.subsequence (S.centre j) (sgn j) δe B χ (Z j) (v j) (Qw j) (Rw j) ∧
      NativeSelectedBubbleWindows u S.subsequence (S.centre j) δe Bret (Z j) (v j ∘ LInv))
    (C₀ : R2 → ℝ) (C₁ : {j : Fin (N + 1) // j ≠ S.zeroIndex} → R2 → ℝ)
    (hCap₀ : ∀ q ∈ Zc, NativeBubbleWindowAreaCap u S.subsequence (fun _ ↦ 0) q (C₀ q))
    (hCap₁ : ∀ j q, q ∈ Z j → NativeBubbleWindowAreaCap u S.subsequence (S.centre j) q (C₁ j q)) :
    let Zall := orderedRootPunctures S.zeroIndex Zc Z
    let A (j : OrderedPhysicalRootSite Zall) := orderedRootAreaCaps S.zeroIndex C₀ C₁ j.1 j.2.1
    ∃ (τ : ℕ → ℕ), StrictMono τ ∧
      ∃ (δ : ℝ), 0 < δ ∧
      ∃ (P : PhysicalAffinePacking u δ (Fintype.card (OrderedPhysicalRootSite Zall)))
        (site : Fin (Fintype.card (OrderedPhysicalRootSite Zall)) ≃ OrderedPhysicalRootSite Zall),
        P.subsequence = S.subsequence ∘ τ ∧
        (∀ k, P.attachment k = ∅) ∧
        ∀ k,
          ∃ C : NativePhysicalRootChart u (S.subsequence ∘ τ) (S.centre (site k).1 ∘ τ)
            (site k).2.1 (A (site k)),
          P.center k = (fun n ↦ compactRootPhysicalCenter C.edge (S.centre (site k).1 (τ n))
            (C.center n)) ∧
          P.scale k = (fun n ↦ compactRootSignedScale C.edge (C.dilation n)) ∧
          P.map k = C.map ∧ P.domain k = C.domain ∧
          (∫ z in P.domain k, boundaryAreaDensity Ω (P.map k) (P.domain k) z) ≤ A (site k) := by
  classical
  let Zall := orderedRootPunctures S.zeroIndex Zc Z
  let A (j : OrderedPhysicalRootSite Zall) := orderedRootAreaCaps S.zeroIndex C₀ C₁ j.1 j.2.1
  obtain ⟨τ,hτ,hστ,hCentral',hSigned'⟩ :=
    retained_cylindrical_common_packing_roots hQ W s p b K c u S hCentral sgn Z v Qw Rw
      hSigned C₀ C₁ hCap₀ hCap₁
  let S' := S.further τ hτ
  have he : IsEmbedding eG := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isEmbedding
  have hRoots (j : OrderedPhysicalRootSite Zall) :
      Nonempty (NativePhysicalRootChart u S'.subsequence (S'.centre j.1) j.2.1 (A j)) := by
    obtain ⟨j,⟨q,hq⟩⟩ := j
    by_cases hj : j = S.zeroIndex
    · subst j
      have hq₀ : q ∈ Zc := by simpa [Zall,orderedRootPunctures] using hq
      have hA : A ⟨S.zeroIndex,⟨q,hq⟩⟩ = C₀ q := by simp [A,orderedRootAreaCaps]
      have hC : S'.centre S.zeroIndex = fun _ ↦ 0 := funext fun n ↦ S.literal_zero (τ n)
      rw [hA,hC]
      exact native_physical_root_chart_of_selected hω (K.family.data c) Gmove he
        u (S.subsequence ∘ τ) (fun _ ↦ 0)
        (retained_cylindrical_central_bubble_graph_input hQ W s p b K c u (S.subsequence ∘ τ)
          (isCompact_closedBall q 1)).1 (hCentral' q hq₀)
    · have hq₁ : q ∈ Z ⟨j,hj⟩ := by simpa [Zall,orderedRootPunctures,hj] using hq
      have hA : A ⟨j,⟨q,hq⟩⟩ = C₁ ⟨j,hj⟩ q := by simp [A,orderedRootAreaCaps,hj]
      rw [hA]
      exact native_physical_root_chart_of_selected hω (ContinuationData.ofStripData Aret) Gfixed he
        u (S.subsequence ∘ τ) (S.centre j ∘ τ)
        (retained_cylindrical_escaping_bubble_graph_input hQ W s p b K c u
          ((hSigned ⟨j,hj⟩).1.refine hτ) (isCompact_closedBall q 1)).1
        (hSigned' ⟨j,hj⟩ q hq₁)
  let R (j : OrderedPhysicalRootSite Zall) := Classical.choice (hRoots j)
  obtain ⟨δ,hδ,P,site,hSubseq,hEmpty,hCenters,hScales,hBody⟩ :=
    physical_affine_packing_of_ordered_roots u S' Zall A R
  refine ⟨τ,hτ,δ,hδ,P,site,hSubseq,hEmpty,fun k ↦ ?_⟩
  obtain ⟨hMap,hDom,hCap⟩ := hBody k
  exact ⟨R (site k),hCenters k,hScales k,hMap,hDom,hCap⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_initial_root_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_initial_root_packing

