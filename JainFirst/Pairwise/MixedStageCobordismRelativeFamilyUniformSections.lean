module

public import JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryCertifiedAmbientFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryFamilyUniformWeightFredholm
public import JainFirst.Pairwise.HamiltonianImageContinuationData

/-! The common family weight admits the actual sphere-product physical
frames and original sections for every relative parameter. -/

public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace Native.StripAnalysis

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

local instance mixedStageCobordismFamilyUniformSectionsExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))



local notation "planes[" j₀ "," j₁ "," m "," fr "," h₀ "," h₁ "]" =>
  cobordismFixedBoundaryTracePlanes j₀ j₁ m fr h₀ h₁

variable {A : StripData (nativeForm D)} {L₀ L₁ : Set (Xₘ D)}
  {input output : HamiltonianChord A L₀ L₁}

/-- The selected frame, geometric end readouts and original tube/section
all refer to the same actual map, in the chosen common interval. -/
structure MixedStageCobordismFamilyPhysicalSections
    {B : StripData (nativeForm D)} {l r : HamiltonianChord B L₀ L₁} (u : Strip B l r)
    (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
    (rate η : ℝ) where
  frame : CobordismFixedBoundaryAmbientFrame (actualInclusion D) u.map
  endReadouts : ∀ d, CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map)
    (u.map (side d,mid)) (!d) rate
  matrixBound : ∃ B ≥ (0 : ℝ), ∀ z ∈ closedStrip,
    ‖fderivWithin ℝ (stripMap frame.matrix) closedStrip z‖ ≤ B
  tube : CobordismFixedBoundaryCompactTube (actualInclusion D) j₀ j₁ u.map frame.matrix
  weighted : ∀ δ : ℝ, 0 ≤ δ → δ < η →
    ∃ C : CobordismFixedBoundarySpatialSectionData B tube δ planes[j₀,j₁,u.map,frame.frame,h₀,h₁],
      C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧
      HasFDerivAt C.sectionMap C.linearization 0 ∧ C.linearization.IsFredholm

/-- The true analytic interval is chosen before the original strip, and
its choice survives literal range relabelling and the exact physical
frame choice. This constructs no new analytic Fredholm argument. -/
theorem exists_mixedStageCobordismRelativeFamilyUniformLabelSections
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hL₀ : (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {Λ C : Type} [Finite C] (family : Λ → StripData (nativeForm D))
    (hZero : ∀ k t x, (family k).hamiltonian (t,x) = 0)
    (p : C → N₀) (q : C → N₁) (hx : ∀ e, j₀ (p e) = j₁ (q e))
    (hTrans : ∀ e, IsCompl (mfderiv I₀ (Iₘ D) j₀ (p e)).range (mfderiv I₁ (Iₘ D) j₁ (q e)).range)
    (hCover : ∀ k (g : HamiltonianChord (family k) L₀ L₁), ∃ e : C, j₀ (p e) = g.val chordStart)
    {K : Set (ℝ × Xₘ D)} (hK : IsClosed K)
    (hEnd : ∀ e t, t ∈ Icc (0 : ℝ) 1 → (t,j₀ (p e)) ∉ K)
    (hFrozen : ∀ k z, z ∉ K →
      (family k).complexStructure.tangentEndomorphism z = A.complexStructure.tangentEndomorphism z) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ k {input output : HamiltonianChord (family k) L₀ L₁} (u : Strip (family k) input output),
        let h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀ :=
          fun s ↦ hRange₀.symm ▸ u.atLower s
        let h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁ :=
          fun s ↦ hRange₁.symm ▸ u.atUpper s
        Nonempty (MixedStageCobordismFamilyPhysicalSections D j₀ j₁ u h₀ h₁ r η) := by
  subst L₀
  subst L₁
  have hω := SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D)
  obtain ⟨r,hr,η,hη,hηr,hFamilies⟩ := exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm
    (i := actualInclusion D) (A := A) (j₀ := j₀) (j₁ := j₁) hω (stripData_freezeSmooth_compatible A 0)
    hL₀ hL₁ family hZero p q hx hTrans hCover hK hEnd hFrozen
  refine ⟨r,hr,η,hη,hηr,?_⟩
  intro k x y u h₀ h₁
  have hFace (b : Bool) (t : ChordInterval) : u.map (side b,t) = u.map (side b,mid) := by
    cases b
    · have h₀' := (u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) y t)
      have h₁' := (u.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) y mid)
      exact h₀'.trans h₁'.symm
    · have h₀' := (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) x t)
      have h₁' := (u.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) x mid)
      exact h₀'.trans h₁'.symm
  obtain ⟨hRead,hChoose⟩ := hFamilies k u
  obtain ⟨F,_,hF,_,hCommon⟩ := exists_mixedStageCobordismRelativeCertifiedRoundFrame D u.map u.smooth
    (fun d ↦ u.map (side d,mid)) hFace hr hRead
  obtain ⟨T,_,hNative⟩ := hChoose F hCommon hF
  obtain ⟨B,hB,hMatrix⟩ :=
    exists_cobordismFixedBoundary_boundedMatrixDerivative F.matrix F.matrix_smooth hr.le hF
  refine ⟨⟨F,hRead,⟨B,hB,hMatrix⟩,T,?_⟩⟩
  intro δ hδ hsmall
  obtain ⟨C,hCentre,hZeroSec,_,hDeriv,hFred⟩ := hNative δ hδ hsmall
  exact ⟨C,hCentre,hZeroSec,hDeriv,hFred⟩

end JainFirst.Pairwise
