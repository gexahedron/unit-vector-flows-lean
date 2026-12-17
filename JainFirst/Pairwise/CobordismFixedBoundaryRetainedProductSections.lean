module

public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections
public import JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame
public import JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndexSlice
public import JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightFredholm
import all JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightSlice
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-! Select the uniform cylindrical charts using the certified product
frame. The identical frame, tube, weight and physical slice are retained
when the compact-factor certificate is passed to the analytic consumer. -/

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

local instance retainedProductSectionsExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- The uniform analytic window supplies the original nonlinear section
and the actual compact-factor frame for that very section. -/
theorem exists_mixedStageCobordismRelativeUniformProductLabelSections
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hL₀ : (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output),
        let h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hRange₀ (u.atLower s)
        let h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hRange₁ (u.atUpper s)
        ∃ P : MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ u h₀ h₁ r η,
          CobordismFixedBoundaryProductFrameCertificate D P.frame := by
  subst L₀
  subst L₁
  have hω := SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D)
  obtain ⟨r,hr,η,hη,hηr,hFamilies⟩ := exists_cobordismFixedBoundary_uniform_actualWeightedFredholm
    (i := actualInclusion D) (A := A) (j₀ := j₀) (j₁ := j₁) hω (stripData_freezeSmooth_compatible A 0)
    hL₀ hL₁ hZero hFinite hTrans
  refine ⟨r,hr,η,hη,hηr,?_⟩
  intro x y u h₀ h₁
  have hFace (b : Bool) (t : ChordInterval) : u.map (side b,t) = u.map (side b,mid) := by
    cases b
    · have h₀' := (u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero y t)
      have h₁' := (u.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero y mid)
      exact h₀'.trans h₁'.symm
    · have h₀' := (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero x t)
      have h₁' := (u.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero x mid)
      exact h₀'.trans h₁'.symm
  obtain ⟨hRead,hChoose⟩ := hFamilies u
  obtain ⟨F,e,hF,hFR,hCommon,hProduct⟩ := exists_mixedStageCobordismRelativeCertifiedRoundProductFrame D u.map u.smooth
    (fun d ↦ u.map (side d,mid)) hFace hr hRead
  obtain ⟨T,C₀,hNative⟩ := hChoose F hCommon hF
  have hRefFred : C₀.linearization.IsFredholm := by
    obtain ⟨C,_,_,hSym,_,hFδ⟩ := hNative 0 le_rfl hη
    rw [C.linearization_eq_centreSymbol, hSym, ← C₀.linearization_eq_centreSymbol] at hFδ
    exact hFδ
  let PF : MixedStageCobordismRelativeNativeRoundProfile D F := ⟨r,e,hr,hRead,hF,hFR,hCommon⟩
  refine ⟨⟨F,PF,rfl,T,C₀,C₀.centre,mixedStageCobordismRelativeNativeSection_zero C₀,C₀.section_hasFDerivAt_zero,hRefFred,?_⟩, hProduct⟩
  have hSlices := cobordismFixedBoundary_actualWeightedIndexSlice_of_uniformSections u hZero F C₀ hr hηr
    hRead hF hNative
  intro δ hδ hsmall
  obtain ⟨C,hCentre,hCZero,hSym,hFD,hFred,hI,hSlicesC⟩ := hSlices δ hδ hsmall
  refine ⟨C,⟨hCentre,hCZero,hSym,hFD,hFred,hI,?_⟩⟩
  intro hn
  obtain ⟨orbit,slice,hJet,hNe,_,_,hD,hIndex,hOnto⟩ := hSlicesC hn
  refine ⟨orbit,slice,hJet,hNe,⟨hD,?_,hOnto⟩⟩
  simpa only [hFD.fderiv,hI] using hIndex

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeUniformProductLabelSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeUniformProductLabelSections
