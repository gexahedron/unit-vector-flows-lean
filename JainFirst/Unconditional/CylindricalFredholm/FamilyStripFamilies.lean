module

public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections
public import JainFirst.Pairwise.MixedStageCobordismRelativeFamilyUniformSections
import all JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightSlice
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-!
# Complete uniform strip families for a frozen-end Hilbert family

The proved family wrapper `exists_mixedStageCobordismRelativeFamilyUniformLabelSections` keeps only
the physical frame, the tube and the weighted sections; it drops the zero-weight reference section
and the weight certificates (same symbol, index equal to the reference, physical translation slice)
that the `CrossBlock` selection type `MixedStageCobordismRelativeUniformStripFamily` requires.

This module restores them.  The proof is the single-datum proof
`exists_mixedStageCobordismRelativeUniformLabelSections` with the analytic theorem replaced by its
family version `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` (same output
per parameter), followed by the generic
`cobordismFixedBoundary_actualWeightedIndexSlice_of_uniformSections`.  The window `(r, η)` is chosen
before the parameter `k` and before the strip.  The hypotheses are exactly those of the proved family
wrapper; no new analytic statement is made.
-/

public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalFredholm

open JainFirst.Pairwise JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise.GraphTrace
  JainFirst.Native.StripAnalysis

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
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

local instance cylindricalFredholmFamilyStripFamiliesExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

variable {A : StripData (nativeForm D)} {L₀ L₁ : Set (Xₘ D)}

/-- **Package 1.** For a Hilbert family whose complex structures agree with the baseline `A` off a
closed set `K` avoiding the chord points, one window `(r, η)`, chosen before the parameter and the
strip, carries for every strip of every member the complete `MixedStageCobordismRelativeUniformStripFamily`:
frame and round profile, tube, zero-weight reference section with Fredholm derivative, and at every
weight `δ < η` the weighted section with the same symbol, index equal to the reference and the physical
translation slice.  Hypotheses: exactly those of
`JainFirst.Pairwise.exists_mixedStageCobordismRelativeFamilyUniformLabelSections`. -/
theorem exists_mixedStageCobordismRelativeFamilyUniformStripFamilies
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
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hRange₀ (u.atLower s)
        let h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hRange₁ (u.atUpper s)
        Nonempty (MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ u h₀ h₁ r η) := by
  subst L₀
  subst L₁
  have hω := SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic D)
  obtain ⟨r,hr,η,hη,hηr,hFamilies⟩ := exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm
    (i := actualInclusion D) (A := A) (j₀ := j₀) (j₁ := j₁) hω (stripData_freezeSmooth_compatible A 0)
    hL₀ hL₁ family hZero p q hx hTrans hCover hK hEnd hFrozen
  refine ⟨r,hr,η,hη,hηr,?_⟩
  intro k x y u h₀ h₁
  have hFace (b : Bool) (t : ChordInterval) : u.map (side b,t) = u.map (side b,mid) := by
    cases b
    · have h₀' := (u.atOutput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) y t)
      have h₁' := (u.atOutput mid).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) y mid)
      exact h₀'.trans h₁'.symm
    · have h₀' := (u.atInput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) x t)
      have h₁' := (u.atInput mid).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) x mid)
      exact h₀'.trans h₁'.symm
  obtain ⟨hRead,hChoose⟩ := hFamilies k u
  obtain ⟨F,e,hF,hFR,hCommon⟩ := exists_mixedStageCobordismRelativeCertifiedRoundFrame D u.map u.smooth
    (fun d ↦ u.map (side d,mid)) hFace hr hRead
  obtain ⟨T,C₀,hNative⟩ := hChoose F hCommon hF
  have hRefFred : C₀.linearization.IsFredholm := by
    obtain ⟨C,_,_,hSym,_,hFδ⟩ := hNative 0 le_rfl hη
    rw [C.linearization_eq_centreSymbol, hSym, ← C₀.linearization_eq_centreSymbol] at hFδ
    exact hFδ
  let PF : MixedStageCobordismRelativeNativeRoundProfile D F := ⟨r,e,hr,hRead,hF,hFR,hCommon⟩
  refine ⟨⟨F,PF,rfl,T,C₀,C₀.centre,mixedStageCobordismRelativeNativeSection_zero C₀,
    C₀.section_hasFDerivAt_zero,hRefFred,?_⟩⟩
  have hSlices := cobordismFixedBoundary_actualWeightedIndexSlice_of_uniformSections u (hZero k) F C₀
    hr hηr hRead hF hNative
  intro δ hδ hsmall
  obtain ⟨C,hCentre,hCZero,hSym,hFD,hFred,hI,hSlicesC⟩ := hSlices δ hδ hsmall
  refine ⟨C,⟨hCentre,hCZero,hSym,hFD,hFred,hI,?_⟩⟩
  intro hn
  obtain ⟨orbit,slice,hJet,hNe,_,_,hD,hIndex,hOnto⟩ := hSlicesC hn
  refine ⟨orbit,slice,hJet,hNe,⟨hD,?_,hOnto⟩⟩
  simpa only [hFD.fderiv,hI] using hIndex

end JainFirst.Unconditional.CylindricalFredholm
