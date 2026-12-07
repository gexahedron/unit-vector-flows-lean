module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingSelected
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonBoundary
public import JainFirst.Pairwise.NativeContinuationConfinement

/-!
# Actual confinement for the same selected moving round trips

The original complete endpoint chords and fixed upper brane are retained.
The exact round-trip lower profile has the same bounds and horizontal tails.
The existing exterior planar barrier therefore confines every native strip
at every nonnegative neck and every relative Hilbert parameter to one original
compact target window. No energy bound, existence or compactness is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeContinuationConfinement
  JainFirst.Pairwise.NativeFloerConfinement
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000


local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) {s : Finset E} {p b : HilbertParameters}

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Icompact" => NativeCylindricalReindex.compactModel edge
local notation "Iedge" => NativeCylindricalAdmissible.Model RD
local notation "Medge" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Λ" => HilbertParameters

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ)

/-- Joint smoothness of the actual retained Hamiltonian in neck, relative
parameter, both source coordinates and the original full target. -/
theorem selectedData_jointSmooth_hamiltonian :
    ContMDiff ((𝓘(ℝ, ℝ × Λ).prod 𝓘(ℝ, ℝ × ℝ)).prod Iedge) 𝓘(ℝ) ∞
      (fun q : ((ℝ × Λ) × (ℝ × ℝ)) × Medge ↦
        (selectedData hQ W Kfirst Ksecond bfirst bsecond q.1.1.1 q.1.1.2).hamiltonian
          (q.1.2, q.2)) := by
  exact relativeData_jointSmooth_hamiltonian Kfirst.family
    (data Kfirst.family Ksecond.family bfirst bsecond)
    (jointSmooth_data_hamiltonian Kfirst.family Ksecond.family bfirst bsecond)

/-- Every original full native round-trip strip is confined in the same
compact window, before the neck and relative parameter are chosen. -/
theorem selectedData_uniform_confinement {T : ℝ} (hT : 0 ≤ T) (c : Λ)
    {input output : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip
      (selectedData hQ W Kfirst Ksecond bfirst bsecond T c)
      (lowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∀ q : ChordInterval × ChordInterval,
      NativeCylindricalEdgeFirst.planarProjection RD (u.map q) ∈
        cylindricalConfinementWindow ((NativeCylindricalAdmissible.bufferedWindow W)) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  obtain ⟨hCh, _, hUp⟩ := boundary_window_bounds G edge hRef upper hUpper hR
    ((NativeCylindricalAdmissible.bufferedWindow W)) s a forward (retainedData hQ W p s b) (retainedData_hamiltonian_zero hQ W s p b)
    (R_w := ((NativeCylindricalAdmissible.bufferedWindow W)).C + 3) (B_w := ((NativeCylindricalAdmissible.bufferedWindow W)).H + 1) (by linarith) (by linarith)
  have hLow : ∀ (d : ChordInterval) (x : Medge),
      x ∈ lowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward T d →
      |(NativeCylindricalEdgeFirst.planarProjection RD x).im| ≤ ((NativeCylindricalAdmissible.bufferedWindow W)).H + 1 ∧
        (((NativeCylindricalAdmissible.bufferedWindow W)).C + 3 < |(NativeCylindricalEdgeFirst.planarProjection RD x).re| →
          (NativeCylindricalEdgeFirst.planarProjection RD x).im ∈
            ({((NativeCylindricalAdmissible.bufferedWindow W)).H, -((NativeCylindricalAdmissible.bufferedWindow W)).H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
              -4 * R * GraphTrace.horizontalTraceRotation.im} : Finset ℝ)) := by
    intro d x hx
    rcases hx with ⟨⟨y, hy⟩, _⟩
    have hre : (NativeCylindricalEdgeFirst.planarProjection RD x).re = y := by
      change x.1.1.re = y
      rw [← hy]
      rfl
    have him : (NativeCylindricalEdgeFirst.planarProjection RD x).im =
        profile ((NativeCylindricalAdmissible.bufferedWindow W)) forward T d y := by
      change x.1.1.im = _
      rw [← hy]
      rfl
    rw [hre, him]
    refine ⟨(profile_bound ((NativeCylindricalAdmissible.bufferedWindow W)) forward hT d y).trans (by linarith), fun hgt ↦ ?_⟩
    have hgt' : ((NativeCylindricalAdmissible.bufferedWindow W)).C + 2 < |y| := by linarith
    rcases lt_abs.1 hgt' with hpos | hneg
    · rw [(profile_horizontal_tails ((NativeCylindricalAdmissible.bufferedWindow W)) forward T d).2 y hpos.le]
      simp
    · rw [(profile_horizontal_tails ((NativeCylindricalAdmissible.bufferedWindow W)) forward T d).1 y (by linarith)]
      simp
  exact native_continuation_mem_window (NativeCylindricalEdgeFirst.planarProjection RD) u
    (((NativeCylindricalAdmissible.bufferedWindow W)).C + 3) (((NativeCylindricalAdmissible.bufferedWindow W)).H + 1)
    {((NativeCylindricalAdmissible.bufferedWindow W)).H, -((NativeCylindricalAdmissible.bufferedWindow W)).H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
      -4 * R * GraphTrace.horizontalTraceRotation.im}
    (hCh chordStart (Or.inl rfl) input)
    (hCh chordStart (Or.inl rfl) output)
    hLow (fun _ x hx ↦ hUp x hx)
    (fun z x hx v ↦ selectedData_exterior_split hQ W Kfirst Ksecond bfirst bsecond
      T c z x v (by
        intro hsmall
        exact hx (interior_subset
          (tight_window_subset_interior_confinement ((NativeCylindricalAdmissible.bufferedWindow W)) hsmall))))
    (fun z x hx ↦ by
      rw [selectedData_exterior_zero_X hQ W Kfirst Ksecond bfirst bsecond T c z x hx,
        map_zero])

end JainFirst.Pairwise.NativeRelativeContinuationMoving

