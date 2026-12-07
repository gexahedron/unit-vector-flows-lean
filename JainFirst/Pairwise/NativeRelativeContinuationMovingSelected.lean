module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingData
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Pairwise.NativeRelativeContinuationWindows
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
import all JainFirst.Floer.ContinuationCore

/-!
# Relative round trips at the identical retained cylindrical member

The two supplied comparison families have opposite directions at the same
retainedData hQ W p s b. Their original selected Hilbert parameters are kept.
The first family's original parameter space also supplies the relative
perturbation. The exact full lower tracks, fixed upper brane, original end
structures and exterior restrictions are retained. The whole central,
possibly nonsplit, almost complex structure is never replaced.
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

/-- The relative homotopy uses the original first family for its permitted
parameter directions and the same two selected members for its ends. -/
def selectedData (T : ℝ) (c : Λ) :
    ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD) :=
  relativeData Kfirst.family
    (data Kfirst.family Ksecond.family bfirst bsecond) T c

theorem selectedData_sameComplexStructure (T : ℝ) (c : Λ) :
    (selectedData hQ W Kfirst Ksecond bfirst bsecond T c).complexStructure =
      (Kfirst.family.data bfirst).complexStructure := by
  rw [selectedData, relativeData_complexStructure, data_sameComplexStructure,
    Kfirst.family.sameComplexStructure]

theorem selectedData_zero (c : Λ) :
    selectedData hQ W Kfirst Ksecond bfirst bsecond 0 c =
      ContinuationData.ofStripData (retainedData hQ W p s b) := by
  unfold selectedData
  rw [relativeData_eq_base_of_nonpos _ _ (T := 0) le_rfl, data_zero]

theorem selectedData_parameter_zero (T : ℝ) :
    selectedData hQ W Kfirst Ksecond bfirst bsecond T 0 =
      data Kfirst.family Ksecond.family bfirst bsecond T :=
  relativeData_parameter_zero Kfirst.family _ T

/-- Both whole autonomous tails have the original Hamiltonian and structure,
for every nonnegative neck and every relative parameter. -/
theorem selectedData_exact_tails {T : ℝ} (hT : 0 ≤ T) (c : Λ) :
    (selectedData hQ W Kfirst Ksecond bfirst bsecond T c).ExactOnStripData (retainedData hQ W p s b)
      (Iic (-T) ∪ Ici (T + 1)) := by
  apply relativeData_exactOnStripData Kfirst.family
    (data Kfirst.family Ksecond.family bfirst bsecond) T c (retainedData hQ W p s b) _
    (data_exact_tails Kfirst.family Ksecond.family bfirst bsecond hT)
  intro r hr
  rcases hr with hr | hr
  · exact Or.inl (by change r ≤ -T at hr; linarith)
  · exact Or.inr (by change T + 1 ≤ r at hr; linarith)

/-- The whole moving lower boundary has the original planar and full-dart
structure readbacks at every intermediate graph, with no central split assumed. -/
theorem selectedData_lower_structure (T : ℝ) (c : Λ)
    (s_len r y : ℝ) (x : Compact)
    (v : TangentSpace Iedge
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height ((NativeCylindricalAdmissible.bufferedWindow W)).outgoingProfile ((NativeCylindricalAdmissible.bufferedWindow W)).incomingProfile r) y,
          x.1), x.2)) :
    let q := ((cobordismFixedPlanarParam
      (PlanarGraphContinuation.height ((NativeCylindricalAdmissible.bufferedWindow W)).outgoingProfile ((NativeCylindricalAdmissible.bufferedWindow W)).incomingProfile r) y,
        x.1), x.2)
    (((selectedData hQ W Kfirst Ksecond bfirst bsecond T c).complexStructure.tangentEndomorphism
      ((s_len, 0), q) v).1.1 = Complex.I * v.1.1) ∧
    mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
      (((selectedData hQ W Kfirst Ksecond bfirst bsecond T c).complexStructure.tangentEndomorphism
          ((s_len, 0), q) v).1.2,
        ((selectedData hQ W Kfirst Ksecond bfirst bsecond T c).complexStructure.tangentEndomorphism
          ((s_len, 0), q) v).2) =
      (originalLower hRef upper hUpper a).toEndomorphism
        (NativeCylindricalReindex.assemble edge x)
        (mfderiv Icompact (sphereProductModel (Dart E))
          (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  dsimp only
  rw [selectedData_sameComplexStructure]
  exact retained_family_lower_structure hQ W Kfirst bfirst s_len r y x v

/-- All complete original end-neighbourhood structures survive unchanged. -/
theorem selectedData_end_neighborhood_structure (T : ℝ) (c : Λ)
    (s_len : ℝ) (i : Fin 3) (t : ℝ)
    {z : ℂ} (hz : z ∈ NativeCylindricalAdmissible.selectedEndNeighborhood (NativeCylindricalAdmissible.bufferedWindow W) i)
    (x : Compact) (v : TangentSpace Iedge ((z, x.1), x.2)) :
    let P := memberFinalData (Q := Q) p (endIndex edge s i)
    let q := ((z, x.1), x.2)
    (((selectedData hQ W Kfirst Ksecond bfirst bsecond T c).complexStructure.tangentEndomorphism
      ((s_len, t), q) v).1.1 = Complex.I * v.1.1) ∧
    mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
      (((selectedData hQ W Kfirst Ksecond bfirst bsecond T c).complexStructure.tangentEndomorphism
          ((s_len, t), q) v).1.2,
        ((selectedData hQ W Kfirst Ksecond bfirst bsecond T c).complexStructure.tangentEndomorphism
          ((s_len, t), q) v).2) =
      P.complexStructure.tangentEndomorphism
        (t, NativeCylindricalReindex.assemble edge x)
        (mfderiv Icompact (sphereProductModel (Dart E))
          (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  dsimp only
  rw [selectedData_sameComplexStructure]
  exact retained_family_end_neighborhood_structure hQ W Kfirst bfirst s_len i t hz x v

/-- Exterior planar splitting is inherited from the same selected cylindrical
datum; the central structure has no added splitting premise. -/
theorem selectedData_exterior_split (T : ℝ) (c : Λ) (z : ℝ × ℝ)
    (x : Medge) (v : TangentSpace Iedge x)
    (hx : x.1.1 ∉ NativeFloerConfinement.window (((NativeCylindricalAdmissible.bufferedWindow W)).C + 2) ((NativeCylindricalAdmissible.bufferedWindow W)).H) :
    mvfderiv Iedge (NativeCylindricalEdgeFirst.planarProjection RD) x
      ((selectedData hQ W Kfirst Ksecond bfirst bsecond T c).complexStructure.tangentEndomorphism
        (z, x) v) =
      Complex.I * mvfderiv Iedge (NativeCylindricalEdgeFirst.planarProjection RD) x v := by
  rw [selectedData_sameComplexStructure]
  exact Kfirst.planar_split_J bfirst z x v hx

/-- All three actual Hamiltonian pieces vanish outside the same original
compact target support. The time and source arguments are unrestricted. -/
theorem selectedData_hamiltonian_outside_target (T : ℝ) (c : Λ)
    (z : ℝ × ℝ) (x : Medge)
    (hx : x ∉ cylindricalCompactPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W)) :
    (selectedData hQ W Kfirst Ksecond bfirst bsecond T c).hamiltonian (z, x) = 0 := by
  have hf (d : Λ) (w : ℝ × ℝ) : Kfirst.family.perturbation d (w, x) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h ↦ hx (Kfirst.family.tsupport_perturbation_subset d h).2)
  have hg (d : Λ) (w : ℝ × ℝ) : Ksecond.family.perturbation d (w, x) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h ↦ hx (Ksecond.family.tsupport_perturbation_subset d h).2)
  rcases z with ⟨r, t⟩
  rw [selectedData, relativeData_hamiltonian, data_hamiltonian, hf, hg, hf,
    add_zero, mul_zero, mul_zero, sub_zero, sub_zero]
  exact retainedData_hamiltonian_zero hQ W s p b t x

/-- The actual Hamiltonian vector field vanishes off the original enlarged
window, so the common exterior equation is preserved for every parameter. -/
theorem selectedData_exterior_zero_X (T : ℝ) (c : Λ) (z : ℝ × ℝ)
    (x : Medge)
    (hx : NativeCylindricalEdgeFirst.planarProjection RD x ∉
      cylindricalConfinementWindow (NativeCylindricalAdmissible.bufferedWindow W)) :
    (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
      (fun y ↦ (selectedData hQ W Kfirst Ksecond bfirst bsecond T c).hamiltonian (z, y)) x = 0 := by
  have htarget : x ∉ cylindricalCompactPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W) := hx
  have hclosed : IsClosed (cylindricalCompactPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W)) :=
    (isCompact_cylindricalCompactPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W)).isClosed
  have heq : (fun y ↦
      (selectedData hQ W Kfirst Ksecond bfirst bsecond T c).hamiltonian (z, y)) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hclosed.isOpen_compl.mem_nhds htarget) fun y hy ↦
      selectedData_hamiltonian_outside_target hQ W Kfirst Ksecond bfirst bsecond T c z y hy
  rw [SmoothTwoForm.hamiltonianVectorField_def, heq.mvfderiv_eq]
  simpa only [SmoothTwoForm.hamiltonianVectorField_def, Pi.zero_apply] using
    congrFun (SmoothTwoForm.hamiltonianVectorField_const
      (NativeCylindricalEdgeFirst.edgeForm RD) 0) x

/-- The same explicit later neck gives exact original entering coefficients
on an entire prescribed translated compact source window. -/
theorem selectedData_left_window (c : Λ) (C : ℝ) {T r : ℝ}
    (hT : max 1 (C + 1) ≤ T) (hr : r ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt (selectedData hQ W Kfirst Ksecond bfirst bsecond T c)
      (Kfirst.family.data bfirst) (r - T, t) (r, t) := by
  have ht1 : 1 ≤ T := (le_max_left _ _).trans hT
  have htC : C + 1 ≤ T := (le_max_right _ _).trans hT
  have hrelative := relativeData_agreesAt_left_window Kfirst.family
    (data Kfirst.family Ksecond.family bfirst bsecond) c C hT hr t
  refine ⟨?_, ?_⟩
  · intro x
    calc
      (selectedData hQ W Kfirst Ksecond bfirst bsecond T c).hamiltonian ((r - T, t), x) =
          (data Kfirst.family Ksecond.family bfirst bsecond T).hamiltonian ((r - T, t), x) :=
        hrelative.1 x
      _ = (Kfirst.family.data bfirst).hamiltonian ((r, t), x) := by
        simpa only [sub_add_cancel] using
          data_hamiltonian_left Kfirst.family Ksecond.family bfirst bsecond ht1
            (s := r - T) (by linarith [hr.2]) t x
  · intro x
    exact (hrelative.2 x).trans
      (data_structure_member Kfirst.family Ksecond.family Kfirst.family
        bfirst bsecond bfirst T (r - T) r t x)

/-- The identical neck bound works for the opposite selected comparison. -/
theorem selectedData_right_window (c : Λ) (C : ℝ) {T r : ℝ}
    (hT : max 1 (C + 1) ≤ T) (hr : r ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt (selectedData hQ W Kfirst Ksecond bfirst bsecond T c)
      (Ksecond.family.data bsecond) (r + T, t) (r, t) := by
  have ht1 : 1 ≤ T := (le_max_left _ _).trans hT
  have htC : C + 1 ≤ T := (le_max_right _ _).trans hT
  have hrelative := relativeData_agreesAt_right_window Kfirst.family
    (data Kfirst.family Ksecond.family bfirst bsecond) c C hT hr t
  refine ⟨?_, ?_⟩
  · intro x
    calc
      (selectedData hQ W Kfirst Ksecond bfirst bsecond T c).hamiltonian ((r + T, t), x) =
          (data Kfirst.family Ksecond.family bfirst bsecond T).hamiltonian ((r + T, t), x) :=
        hrelative.1 x
      _ = (Ksecond.family.data bsecond).hamiltonian ((r, t), x) := by
        simpa only [add_sub_cancel_right] using
          data_hamiltonian_right Kfirst.family Ksecond.family bfirst bsecond ht1
            (s := r + T) (by linarith [hr.1]) t x
  · intro x
    exact (hrelative.2 x).trans
      (data_structure_member Kfirst.family Ksecond.family Ksecond.family
        bfirst bsecond bsecond T (r + T) r t x)

end JainFirst.Pairwise.NativeRelativeContinuationMoving

