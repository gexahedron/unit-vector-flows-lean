module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionCommonLocal
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingWitness

/-! Terminal physical bubbles at all originally selected cylindrical
concentration points can be kept on a single common further subsequence.
No additional concentration is selected here. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 950000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

section Stability
variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ,R2) I

/-- The same scales, original signed clearance, exact curve and all jets
survive the prescribed common refinement. -/
theorem SelectedNativePhysicalPackingRootOn.refine
    (hf : form.IsNondegenerate)
    {G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)} {e : R2 × M → W} {K : Set M}
    {B : Bool → Set M} {w : ℕ → ℂ → R2 × M} {p : R2} {A : ℝ}
    (h : SelectedNativePhysicalPackingRootOn hf D G e K B w p A) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    SelectedNativePhysicalPackingRootOn hf D G e K B (w ∘ ρ) p A := by
  obtain ⟨c,ε,hε,hc,hε₀,hCase⟩ := h
  refine ⟨c ∘ ρ,ε ∘ ρ,fun n ↦ hε (ρ n),hc.comp hρ.tendsto_atTop,
    hε₀.comp hρ.tendsto_atTop,?_⟩
  rcases hCase with ⟨hLeft,hRight,Γ,s,hΓ,hCR,hBase,hInt,hArea,hNC,hPos,hA,hS,hInf,hSK,hV,hJ⟩ |
    ⟨top,hEdge,b,hb,hGap,Γ,hΓ,hCR,hBase,hArea,hDisc,hV,hJ⟩
  · left
    refine ⟨hLeft.comp hρ.tendsto_atTop,hRight.comp hρ.tendsto_atTop,
      Γ,s,hΓ,hCR,hBase,hInt,hArea,hNC,hPos,hA,hS,hInf,hSK,?_,fun p k ↦
        level_window_convergence_subsequence (hJ p k) hρ⟩
    rw [← tendstoLocallyUniformlyOn_univ] at hV ⊢
    exact level_window_convergence_subsequence hV hρ
  · exact Or.inr ⟨top,hEdge,b,hb,hGap.comp hρ.tendsto_atTop,Γ,hΓ,hCR,hBase,hArea,hDisc,
      level_window_convergence_subsequence hV hρ,fun p k ↦ level_window_convergence_subsequence (hJ p k) hρ⟩

end Stability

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
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (incl : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))





/-- A single strict refinement yields all first physical bubbles with
their individual original local physical mass caps on the unchanged
central and signed cylindrical concentration points. -/
theorem retained_cylindrical_common_packing_roots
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
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (S.subsequence ∘ τ) ∧
      (∀ q ∈ Zc, SelectedNativePhysicalPackingRootOn hω (K.family.data c) Gmove eG Bret
        (fun top ↦ if top then Uret else Lret (stripParameter (L (LInv q)).1))
        (selectedWindowGaugedComplexGraph Gmove u (S.subsequence ∘ τ) (fun _ ↦ 0)) q (C₀ q)) ∧
      ∀ j, ∀ q ∈ Z j, SelectedNativePhysicalPackingRootOn hω (ContinuationData.ofStripData Aret) Gfixed eG Bret
        (fun top ↦ if top then Uret else Lret (if sgn j then chordFinish else chordStart))
        (selectedWindowGaugedComplexGraph Gfixed u (S.subsequence ∘ τ) (S.centre j ∘ τ)) q (C₁ j q) := by
  classical
  let J := {j : Fin (N + 1) // j ≠ S.zeroIndex}
  let a₀ (j : Option J) : ℕ → ℝ := j.elim (fun _ ↦ 0) (fun i ↦ S.centre i)
  let d₀ (j : Option J) := j.elim δc (fun _ ↦ δe)
  let Z₀ (j : Option J) := j.elim Zc Z
  let v₀ (j : Option J) := j.elim vc (fun i ↦ v i ∘ LInv)
  let Cert (j : Option J) (q : R2) (σ' : ℕ → ℕ) (shift : ℕ → ℝ) : Prop :=
    match j with
    | none => SelectedNativePhysicalPackingRootOn hω (K.family.data c) Gmove eG Bret
        (fun top ↦ if top then Uret else Lret (stripParameter (L (LInv q)).1))
        (selectedWindowGaugedComplexGraph Gmove u σ' shift) q (C₀ q)
    | some i => SelectedNativePhysicalPackingRootOn hω (ContinuationData.ofStripData Aret) Gfixed eG Bret
        (fun top ↦ if top then Uret else Lret (if sgn i then chordFinish else chordStart))
        (selectedWindowGaugedComplexGraph Gfixed u σ' shift) q (C₁ i q)
  have hSel (j : Option J) : NativeSelectedBubbleWindows u S.subsequence (a₀ j) (d₀ j)
      Bret (Z₀ j) (v₀ j) := by
    cases j with
    | none => exact hCentral
    | some j => exact (hSigned j).2
  have hKeep : ∀ j q, q ∈ Z₀ j → ∀ τ ρ : ℕ → ℕ, StrictMono τ → StrictMono ρ →
      Cert j q (S.subsequence ∘ τ) (a₀ j ∘ τ) →
      Cert j q (S.subsequence ∘ (τ ∘ ρ)) (a₀ j ∘ (τ ∘ ρ)) := by
    intro j q _ τ ρ _ hρ hPrev
    cases j with
    | none => exact SelectedNativePhysicalPackingRootOn.refine (G := Gmove) (e := eG) hω hPrev hρ
    | some j => exact SelectedNativePhysicalPackingRootOn.refine (G := Gfixed) (e := eG) hω hPrev hρ
  have hExtract : ∀ j q, q ∈ Z₀ j → ∀ τ : ℕ → ℕ, StrictMono τ →
      NativeSelectedBubbleWindows u (S.subsequence ∘ τ) (a₀ j ∘ τ) (d₀ j) Bret (Z₀ j) (v₀ j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Cert j q (S.subsequence ∘ (τ ∘ ρ)) (a₀ j ∘ (τ ∘ ρ)) := by
    intro j q hq τ hτ hW
    cases j with
    | none =>
      obtain ⟨U,hU,hNear,hA⟩ := (hCap₀ q hq).refine hτ
      obtain ⟨ρ,hρ,_,hBubble⟩ := retained_cylindrical_central_packing_root_at hQ W s p b K c u
        hW hq hU hNear hA
      exact ⟨ρ,hρ,hBubble⟩
    | some j =>
      obtain ⟨U,hU,hNear,hA⟩ := (hCap₁ j q hq).refine hτ
      obtain ⟨ρ,hρ,_,hBubble⟩ := retained_cylindrical_escaping_packing_root_at hQ W s p b K c u
        ((hSigned j).1.refine hτ) hW hq hU hNear hA
      exact ⟨ρ,hρ,hBubble⟩
  obtain ⟨τ,hτ,hστ,_,hResult⟩ :=
    common_selected_bubble_refinement u S.subsequence S.strict_subsequence a₀ d₀ (fun _ ↦ Bret)
      Z₀ v₀ hSel Cert hKeep hExtract
  exact ⟨τ,hτ,hστ,fun q hq ↦ hResult none q hq,fun j q hq ↦ hResult (some j) q hq⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles



/-- info: 'JainFirst.Unconditional.ContinuationBubbles.SelectedNativePhysicalPackingRootOn.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.SelectedNativePhysicalPackingRootOn.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_common_packing_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_common_packing_roots
