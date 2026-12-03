module

public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-!
# The signed native integer on the entire carrier-wide weight window

A whole finite transverse chord carrier fixes the analytic interval.
For each original strip the section family holds fixed its physical
frame, tube and chosen zero-weight derivative. The signed comparison
is evaluated on those exact zero-weight derivatives and transferred
through the already verified no-shrink index equality at every weight.
-/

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

local instance mixedStageCobordismRelativeUniformSignedExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D))

/-- One global choice of the same original physical section family for
each actual strip on the fixed carrier, using the same two ranges. -/
@[expose] def MixedStageCobordismRelativeUniformFamilySelection
    {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (A : StripData (nativeForm D)) (r η : ℝ) : Type :=
  ∀ {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output),
    let h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀ :=
      fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hRange₀ (u.atLower s)
    let h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁ :=
      fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hRange₁ (u.atUpper s)
    MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ u h₀ h₁ r η

variable {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))


variable (hj₀ : range j₀ = (cobordismFixedBoundaryLower profile P)) (hj₁ : range j₁ = (cobordismFixedBoundaryUpper hR rest))
  (C : MixedStageCobordismRelativeSections D (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
  (hC₀ : ∀ x (hx : j₀ x ∈ (cobordismFixedBoundaryLower profile P)), C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ (cobordismFixedBoundaryUpper hR rest)), C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
  {A : StripData (nativeForm D)}
  {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)}
  (u v : Strip A input output)


variable
  (hU₀ : ∀ (s : ChordInterval), u.map (s,chordStart) ∈ range j₀)
  (hU₁ : ∀ (s : ChordInterval), u.map (s,chordFinish) ∈ range j₁)
  (hV₀ : ∀ (s : ChordInterval), v.map (s,chordStart) ∈ range j₀)
  (hV₁ : ∀ (s : ChordInterval), v.map (s,chordFinish) ∈ range j₁)


/-- The selected pair has its exact signed difference at the zero-weight
reference and for the same sections at every uniformly allowed weight. -/
@[expose] def MixedStageCobordismRelativeUniformPairReadout
    {r η : ℝ}
    (U : MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ u hU₀ hU₁ r η)
    (V : MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ v hV₀ hV₁ r η) : Prop :=
  MixedStageCobordismRelativeActualClassIndexReadout D hR profile P rest C u v
    (U.reference.linearization.index - V.reference.linearization.index) ∧
  ∀ δ : ℝ, 0 ≤ δ → δ < η →
    ∃ (Cδ : CobordismFixedBoundarySpatialSectionData A U.tube δ planes[j₀,j₁,u.map,U.frame.frame,hU₀,hU₁])
      (Dδ : CobordismFixedBoundarySpatialSectionData A V.tube δ planes[j₀,j₁,v.map,V.frame.frame,hV₀,hV₁]),
      MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u U.frame hU₀ hU₁ U.reference Cδ ∧
      MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ v V.frame hV₀ hV₁ V.reference Dδ ∧
      MixedStageCobordismRelativeActualClassIndexReadout D hR profile P rest C u v
        ((fderiv ℝ Cδ.sectionMap 0).index - (fderiv ℝ Dδ.sectionMap 0).index)

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- No further shrinking of a known uniform window is needed once its
own two zero-weight sections have the actual signed index difference. -/
theorem mixedStageCobordismRelativeUniformPairReadout_of_reference
    {r η : ℝ}
    (U : MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ u hU₀ hU₁ r η)
    (V : MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ v hV₀ hV₁ r η)
    (hSigned : MixedStageCobordismRelativeActualClassIndexReadout D hR profile P rest C u v
      (U.reference.linearization.index - V.reference.linearization.index)) :
    MixedStageCobordismRelativeUniformPairReadout D j₀ j₁ hR profile P rest C u v hU₀ hU₁ hV₀ hV₁ U V := by
  refine ⟨hSigned,fun δ hδ hsmall ↦ ?_⟩
  obtain ⟨Cδ,hCδ⟩ := U.weighted δ hδ hsmall
  obtain ⟨Dδ,hDδ⟩ := V.weighted δ hδ hsmall
  refine ⟨Cδ,Dδ,hCδ,hDδ,?_⟩
  rw [hCδ.derivative.fderiv, hDδ.derivative.fderiv, hCδ.index_eq_reference, hDδ.index_eq_reference]
  exact hSigned

include hj₀ hj₁ hC₀ hC₁ in
/-- For one actual finite transverse zero-H chord carrier, choose the
original completed already verified analytic family on one common
weight window. For every same-ended pair, every weight in that entire
window has the full native signed disc-class difference of the original
derivatives and the corresponding physical linear slice certificates. -/
theorem exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hFinite : Finite (HamiltonianChord A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest))
      (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∃ selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η,
      ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)}
        (u v : Strip A input output),
        let hu₀ : ∀ s, u.map (s,chordStart) ∈ range j₀ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hj₀ (u.atLower s)
        let hu₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hj₁ (u.atUpper s)
        let hv₀ : ∀ s, v.map (s,chordStart) ∈ range j₀ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hj₀ (v.atLower s)
        let hv₁ : ∀ s, v.map (s,chordFinish) ∈ range j₁ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hj₁ (v.atUpper s)
        MixedStageCobordismRelativeUniformPairReadout D j₀ j₁ hR profile P rest C u v hu₀ hu₁ hv₀ hv₁
          (selection u) (selection v) := by
  obtain ⟨r,hr,η,hη,hηr,hFamilies⟩ := exists_mixedStageCobordismRelativeUniformLabelSections D j₀ j₁ hj₀ hj₁
    hL₀ hL₁ hZero hFinite hTrans
  let selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η :=
    fun {_ _} w ↦ Classical.choice (hFamilies w)
  refine ⟨r,hr,η,hη,hηr,selection,?_⟩
  intro x y w z hw₀ hw₁ hz₀ hz₁
  let g (b : Bool) := if b then x else y
  have hMid (b : Bool) : w.map (side b,mid) = (g b).val chordStart := by
    cases b
    · exact (w.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero y mid)
    · exact (w.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero x mid)
  have hp (b : Bool) : ∃ p, j₀ p = (g b).val chordStart :=
    Set.mem_range.mp (mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hj₀ (g b).property.1)
  have hq (b : Bool) : ∃ q, j₁ q = (g b).val chordStart := by
    obtain ⟨q,hq⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hj₁ (g b).property.2.1)
    exact ⟨q,hq.trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero (g b) chordFinish)⟩
  choose a₀ ha₀ using hp
  choose a₁ ha₁ using hq
  have hGap (b : Bool) : Disjoint (mfderiv I₀ (Iₘ D) j₀ (a₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (a₁ b)).range :=
    (hTrans (g b) (a₀ b) (a₁ b) (ha₀ b) (ha₁ b)).disjoint
  let U := selection w
  let V := selection z
  have hSigned := mixedStageCobordismRelativeActualZeroWeightDifference_eq_disc
    D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ w z U.frame V.frame hw₀ hw₁ hz₀ hz₁ U.reference V.reference
    U.profile V.profile hZero (hω D).isNondegenerate hL₀ hL₁ a₀ a₁
    (fun b ↦ (ha₀ b).trans (hMid b).symm) (fun b ↦ (ha₁ b).trans (hMid b).symm) hGap
  exact mixedStageCobordismRelativeUniformPairReadout_of_reference
    D j₀ j₁ hR profile P rest C w z hw₀ hw₁ hz₀ hz₁ U V hSigned

end JainFirst.Pairwise
