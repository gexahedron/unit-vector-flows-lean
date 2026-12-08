module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionPhysical
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsRefinement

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
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ,R2) I

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NormedSpace ℝ W] in
/-- All exact terminal geometry, marked values, physical area and map
jets remain the same on any supplied strict refinement. -/
theorem SelectedNativePhysicalBubbleOn.refine
    {G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)} {e : R2 × M → W} {K : Set M}
    {B : Bool → Set M} {w : ℕ → ℂ → R2 × M} {p : R2} {A : ℝ}
    (h : SelectedNativePhysicalBubbleOn D G e K B w p A) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    SelectedNativePhysicalBubbleOn D G e K B (w ∘ ρ) p A := by
  obtain ⟨c,ε,hε,hc,hε₀,hCase⟩ := h
  refine ⟨c ∘ ρ,ε ∘ ρ,fun n ↦ hε (ρ n),hc.comp hρ.tendsto_atTop,
    hε₀.comp hρ.tendsto_atTop,?_⟩
  rcases hCase with ⟨Γ,s,hΓ,hNC,hPos,hA,hS,hInf,hSK,hV,hJ⟩ |
    ⟨top,hEdge,Γ,hΓ,hDisc,hV,hJ⟩
  · left
    refine ⟨Γ,s,hΓ,hNC,hPos,hA,hS,hInf,hSK,?_,fun p k ↦
      level_window_convergence_subsequence (hJ p k) hρ⟩
    rw [← tendstoLocallyUniformlyOn_univ] at hV ⊢
    exact level_window_convergence_subsequence hV hρ
  · exact Or.inr ⟨top,hEdge,Γ,hΓ,hDisc,level_window_convergence_subsequence hV hρ,
      fun p k ↦ level_window_convergence_subsequence (hJ p k) hρ⟩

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
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))





/-- A single strict refinement yields all first physical bubbles at the
unchanged central and signed cylindrical concentration points. The upper
bound is the original total physical budget; individual windows can use
the sharper local-area theorem before this finite diagonalization. -/
theorem retained_cylindrical_common_first_bubbles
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
    (hB : ∀ n, (u n).energy ≤ B) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (S.subsequence ∘ τ) ∧
      (∀ q ∈ Zc, SelectedNativePhysicalBubbleOn (K.family.data c) Gmove eG Bret
        (fun top ↦ if top then Uret else Lret (stripParameter (L (LInv q)).1))
        (selectedWindowGaugedComplexGraph Gmove u (S.subsequence ∘ τ) (fun _ ↦ 0)) q B) ∧
      ∀ j, ∀ q ∈ Z j, SelectedNativePhysicalBubbleOn (ContinuationData.ofStripData Aret) Gfixed eG Bret
        (fun top ↦ if top then Uret else Lret (if sgn j then chordFinish else chordStart))
        (selectedWindowGaugedComplexGraph Gfixed u (S.subsequence ∘ τ) (S.centre j ∘ τ)) q B := by
  classical
  let J := {j : Fin (N + 1) // j ≠ S.zeroIndex}
  let a₀ (j : Option J) : ℕ → ℝ := j.elim (fun _ ↦ 0) (fun i ↦ S.centre i)
  let d₀ (j : Option J) := j.elim δc (fun _ ↦ δe)
  let Z₀ (j : Option J) := j.elim Zc Z
  let v₀ (j : Option J) := j.elim vc (fun i ↦ v i ∘ LInv)
  let Cert (j : Option J) (q : R2) (σ' : ℕ → ℕ) (shift : ℕ → ℝ) : Prop :=
    match j with
    | none => SelectedNativePhysicalBubbleOn (K.family.data c) Gmove eG Bret
        (fun top ↦ if top then Uret else Lret (stripParameter (L (LInv q)).1))
        (selectedWindowGaugedComplexGraph Gmove u σ' shift) q B
    | some i => SelectedNativePhysicalBubbleOn (ContinuationData.ofStripData Aret) Gfixed eG Bret
        (fun top ↦ if top then Uret else Lret (if sgn i then chordFinish else chordStart))
        (selectedWindowGaugedComplexGraph Gfixed u σ' shift) q B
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
    | none => exact SelectedNativePhysicalBubbleOn.refine hPrev hρ
    | some j => exact SelectedNativePhysicalBubbleOn.refine hPrev hρ
  have hExtract : ∀ j q, q ∈ Z₀ j → ∀ τ : ℕ → ℕ, StrictMono τ →
      NativeSelectedBubbleWindows u (S.subsequence ∘ τ) (a₀ j ∘ τ) (d₀ j) Bret (Z₀ j) (v₀ j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Cert j q (S.subsequence ∘ (τ ∘ ρ)) (a₀ j ∘ (τ ∘ ρ)) := by
    intro j q hq τ hτ hW
    cases j with
    | none =>
      obtain ⟨ρ,hρ,_,hBubble⟩ := retained_cylindrical_central_native_bubble_at hQ W s p b K c u
        hW hq MeasurableSet.univ Filter.univ_mem
        (Eventually.of_forall fun n ↦ ((selected_shifted_bubble_density_control u (S.subsequence ∘ τ)
          (fun _ ↦ 0) n).2.2 univ).trans (hB ((S.subsequence ∘ τ) n)))
      exact ⟨ρ,hρ,hBubble⟩
    | some j =>
      obtain ⟨ρ,hρ,_,hBubble⟩ := retained_cylindrical_escaping_native_bubble_at hQ W s p b K c u
        ((hSigned j).1.refine hτ) hW hq MeasurableSet.univ Filter.univ_mem
        (Eventually.of_forall fun n ↦ ((selected_shifted_bubble_density_control u (S.subsequence ∘ τ)
          (S.centre j ∘ τ) n).2.2 univ).trans (hB ((S.subsequence ∘ τ) n)))
      exact ⟨ρ,hρ,hBubble⟩
  obtain ⟨τ,hτ,hστ,_,hResult⟩ :=
    common_selected_bubble_refinement u S.subsequence S.strict_subsequence a₀ d₀ (fun _ ↦ Bret)
      Z₀ v₀ hSel Cert hKeep hExtract
  exact ⟨τ,hτ,hστ,fun q hq ↦ hResult none q hq,fun j q hq ↦ hResult (some j) q hq⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.SelectedNativePhysicalBubbleOn.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.SelectedNativePhysicalBubbleOn.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_common_first_bubbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_common_first_bubbles

