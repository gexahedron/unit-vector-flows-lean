module

public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry
public import JainFirst.Native.GluingConstantStrip
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripParameterInverse
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Boundary geometry for the selected cylindrical comparison datum

The moving lower track and fixed upper brane depend on the retained reference data and window.
Their planar bounds, including the complete endpoint chord paths, hold for every strip datum
whose Hamiltonian vanishes. No equality with the seed cylindrical complex structure is needed.
This allows the same construction to use the selected supported family member literally.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeContinuationConfinement
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeFloerConfinement
  JainFirst.Pairwise.NativePlanarBarrier
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- Helper: `ContinuationData.ofStripData A` has exact strip data `A` on any longitudinal subset. -/
theorem exactOnStripData_ofStripData {E' H' M' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {form : SmoothTwoForm I' M'} (A : StripData form) (Sset : Set ℝ) :
    (ContinuationData.ofStripData A).ExactOnStripData A Sset where
  hamiltonian _ _ _ _ := rfl
  complexStructure _ _ t x := by
    ext v
    simp only [ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

section Boundary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M_cyl" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

omit [Fintype V] in
/-- Unified window bounds for end chords, moving lower track, and fixed upper track for any window
`window R_w B_w` containing the tight unperturbed rectangle `window (W.C + 2) W.H`. -/
theorem boundary_window_bounds
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a_cyl : Dart E → Vec3)
    (forward : Bool)
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm RD))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) {R_w B_w : ℝ} (hRw : W.C + 2 ≤ R_w) (hBw : W.H ≤ B_w) :
    let F_win : Finset ℝ :=
      {W.H, -W.H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
        -4 * R * GraphTrace.horizontalTraceRotation.im}
    (∀ (c : ChordInterval), (c = chordStart ∨ c = chordFinish) →
      ∀ (ch : HamiltonianChord
        A
        (movingLowerTrack G edge hRef upper hUpper W a_cyl forward c)
        (upperBrane edge hR s).support) (t : ChordInterval),
      NativeCylindricalEdgeFirst.planarProjection RD (ch.val t) ∈ window R_w B_w) ∧
    (∀ (c : ChordInterval) (p : M_cyl),
      p ∈ movingLowerTrack G edge hRef upper hUpper W a_cyl forward c →
      |(NativeCylindricalEdgeFirst.planarProjection RD p).im| ≤ B_w ∧
        (R_w < |(NativeCylindricalEdgeFirst.planarProjection RD p).re| →
          (NativeCylindricalEdgeFirst.planarProjection RD p).im ∈ F_win)) ∧
    (∀ (p : M_cyl), p ∈ (upperBrane edge hR s).support →
      |(NativeCylindricalEdgeFirst.planarProjection RD p).im| ≤ B_w ∧
        (R_w < |(NativeCylindricalEdgeFirst.planarProjection RD p).re| →
          (NativeCylindricalEdgeFirst.planarProjection RD p).im ∈ F_win)) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- End chords (constant by zero Hamiltonian, at outgoing or incoming crossings)
    intro c hc ch t
    have hconst : ch.val t = ch.val chordStart :=
      Native.Gluing.chord_constant_of_zeroHamiltonian _
        hZero ch t
    have hconst_fin : ch.val chordFinish = ch.val chordStart :=
      Native.Gluing.chord_constant_of_zeroHamiltonian _
        hZero ch chordFinish
    let p := ch.val chordStart
    have hp_low : p ∈ movingLowerTrack G edge hRef upper hUpper W a_cyl forward c := ch.property.1
    have hp_up : p ∈ cobordismFixedBoundaryUpper hR (remainingStage edge s) := by
      rw [← upperBrane_support edge hR s]
      simpa only [p, ← hconst_fin] using ch.property.2.1
    rw [hconst]
    have hclk : movingBoundaryClock forward c = 0 ∨ movingBoundaryClock forward c = 1 := by
      rcases hc with rfl | rfl
      · rw [movingBoundaryClock_chordStart]; cases forward <;> simp
      · rw [movingBoundaryClock_chordFinish]; cases forward <;> simp
    rcases hp_low with ⟨⟨x, hx⟩, _⟩
    have hproj : NativeCylindricalEdgeFirst.planarProjection RD p = p.1.1 := rfl
    rw [hproj, ← hx]
    rcases hclk with h0 | h1
    · have hprof : movingProfile W forward c = W.outgoingProfile := by
        funext y
        simp [movingProfile, h0, PlanarGraphContinuation.height]
      rw [hprof] at hx ⊢
      have htr : (cobordismFixedPlanarParam W.outgoingProfile x, p.1.2) ∈ cylindricalTrace hR := by
        simpa only [hx] using hp_up.1
      have hinc := (W.outgoing_incidence x p.1.2).1 htr
      have hcross := W.outgoingCrossing_mem
      have hht := W.outgoing_height_mem
      have hy : W.outgoingProfile x = -4 * R * GraphTrace.horizontalTraceRotation.im := by
        rw [hinc.1]
        exact (W.outgoing_level_iff W.outgoingCrossing).2 rfl
      refine ⟨?_, ?_⟩
      · change |x| ≤ R_w
        rw [hinc.1, abs_le]
        exact ⟨by linarith [W.Cpos, hcross.1], by linarith [hcross.2]⟩
      · change |W.outgoingProfile x| ≤ B_w
        rw [hy, abs_le]
        exact ⟨by linarith [hht.1], by linarith [hht.2]⟩
    · have hprof : movingProfile W forward c = W.incomingProfile := by
        funext y
        simp [movingProfile, h1, PlanarGraphContinuation.height]
      rw [hprof] at hx ⊢
      have htr : (cobordismFixedPlanarParam W.incomingProfile x, p.1.2) ∈ cylindricalTrace hR := by
        simpa only [hx] using hp_up.1
      rcases (W.incoming_incidence x p.1.2).1 htr with ⟨hxeq, _⟩ | ⟨hxeq, _⟩
      · have hcross := W.torusCrossing_mem
        have hy : W.incomingProfile x = 0 := by
          rw [hxeq]
          exact (W.torus_level_iff W.torusCrossing).2 rfl
        refine ⟨?_, ?_⟩
        · change |x| ≤ R_w
          rw [hxeq, abs_le]
          exact ⟨by linarith [hcross.1], by linarith [W.Cpos, hcross.2]⟩
        · change |W.incomingProfile x| ≤ B_w
          rw [hy, abs_zero]
          linarith [W.Hpos]
      · have hcross := W.antidiagonalCrossing_mem
        have hht := W.antidiagonal_height_mem
        have hy : W.incomingProfile x = 8 * R * GraphTrace.horizontalTraceRotation.im := by
          rw [hxeq]
          exact (W.antidiagonal_level_iff W.antidiagonalCrossing).2 rfl
        refine ⟨?_, ?_⟩
        · change |x| ≤ R_w
          rw [hxeq, abs_le]
          exact ⟨by linarith [hcross.1], by linarith [W.Cpos, hcross.2]⟩
        · change |W.incomingProfile x| ≤ B_w
          rw [hy, abs_le]
          exact ⟨by linarith [hht.1], by linarith [hht.2]⟩
  · -- Moving lower boundary track
    intro c p hp
    rcases hp with ⟨⟨x, hx⟩, _⟩
    have hre : (NativeCylindricalEdgeFirst.planarProjection RD p).re = x := by
      change p.1.1.re = x
      rw [← hx]
      rfl
    have him : (NativeCylindricalEdgeFirst.planarProjection RD p).im =
        movingProfile W forward c x := by
      change p.1.1.im = _
      rw [← hx]
      rfl
    rw [hre, him]
    refine ⟨(cylindricalTestProfiles_moving_bounds W.Hpos.le W.C
      (movingBoundaryClock_mem_Icc forward c) x).trans hBw, fun hgt ↦ ?_⟩
    have hgt' : W.C + 2 < |x| := lt_of_le_of_lt hRw hgt
    rcases lt_abs.1 hgt' with hpos | hneg
    · have ht := (cylindricalTestProfiles_moving_tails W.Cpos W.H
        (movingBoundaryClock forward c)).2 x hpos.le
      change movingProfile W forward c x = -W.H at ht
      rw [ht]
      simp
    · have ht := (cylindricalTestProfiles_moving_tails W.Cpos W.H
        (movingBoundaryClock forward c)).1 x (by linarith)
      change movingProfile W forward c x = W.H at ht
      rw [ht]
      simp
  · -- Fixed upper boundary track
    intro p hp
    rw [upperBrane_support edge hR s] at hp
    have htr : p.1 ∈ cylindricalTrace hR := hp.1
    refine ⟨(W.band p.1 htr).trans (W.band_lt_H.le.trans hBw), fun hgt ↦ ?_⟩
    change R_w < |p.1.1.re| at hgt
    have hgt' : W.C < |p.1.1.re| := by linarith [W.Cpos]
    rcases lt_abs.1 hgt' with hpos | hneg
    · have hr := (W.right p.1 hpos).1 htr
      change p.1.1.im ∈ _
      rw [hr.1]
      simp
    · rcases (W.left p.1 (by linarith)).1 htr with htor | hanti
      · change p.1.1.im ∈ _
        rw [htor.1]
        simp
      · change p.1.1.im ∈ _
        rw [hanti.1]
        simp

end Boundary

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
