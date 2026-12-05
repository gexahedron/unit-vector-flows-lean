module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleUniversal
public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertJointFromRegion

/-!
# X1: the joint section of the retained family at every cross-incoming strip

Agent `crx` (5 Dec 2026), package X1 of `research/agents/cyl_regularity/survey/PLAN.md`.

For an admissible family `F : NativeCylindricalAdmissible.Family D (bufferedWindow W) base` over a
zero-Hamiltonian baseline (in the frozen statement: the retained `ActualFamily`, node
`cylindrical-test-curves--admissible-perturbations`, with `base = actualSharedData …`), at any member `F.data b`
and any cross-incoming strip `u` (the two exterior chords start at the heights `0` and `8R·Im(rot)`, in either
order) with a Fredholm original spatial chart `C`, the full smooth joint weighted section in that chart exists
(normed joint section on the closure of the actual free region) and the joint derivative
`C.linearization.coprod L` is onto.

This is `exists_cobordismFixedBoundary_hilbertJointSection_of_activeRegion` with exactly the field wiring of the
proved universal-surjectivity theorem `ActualFamily.universal_surjective_of_fredholm`
(`NativeCylindricalAdmissibleUniversal.lean:92`): the Cayley/Hilbert representation of `F`, its active cutoff on
the free region, the protected incoming chords, the regular free-region visit (`crossIncoming_free_visit`) and
nonstationarity of cross-fibre strips (`cobordismFixedBoundary_crossFibre_nonstationary`). The only property of
the baseline used is its zero Hamiltonian. No family is constructed here.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Cross

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.NativeInterface.V2 JainFirst.Native.Slice.Block.F3 JainFirst.Native.StripAnalysis JainFirst.UREG
  JainFirst.Pairwise.NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]

local instance : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Every incoming chord of every member of an admissible family over a zero-Hamiltonian baseline is disjoint
from the closure of the free region (generic form of `ActualFamily.incoming_chord_protected`). -/
theorem family_incoming_chord_protected {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR}
    {base : StripData (form D)} (hBase : ∀ t x, base.hamiltonian (t, x) = 0)
    (F : Family D W base) (b : HilbertParameters)
    (P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))
    (g : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) (t : ChordInterval) :
    ((t : ℝ), g.val t) ∉ closure (freeRegion D W) := by
  have hZero (t : ℝ) (x : Target D) : (F.data b).hamiltonian (t, x) = 0 := by
    rw [F.sameHamiltonian b]
    exact hBase t x
  rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (F.data b) hZero g t]
  apply not_mem_closure_freeRegion_of_exterior D W
  apply NativeCylindricalDiagonal.incomingGraph_exterior W
  obtain ⟨y, hy⟩ := g.property.1.1
  rw [← hy]
  rfl

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {base : StripData (form D)} (hBase : ∀ t x, base.hamiltonian (t, x) = 0)
  (F : Family D (bufferedWindow W) base)

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀ (Model D) ∞ N₀ (Target D)}
  {j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Target D)}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))} {rest : Set (D → UnitSphere)}
  {b : HilbertParameters}
  {input output : HamiltonianChord (F.data b)
    (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
    (cobordismFixedBoundaryUpper hR rest)}
  (u : Strip (F.data b) input output)
  {frame : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u.map}
  {tube : CobordismFixedBoundaryCompactTube
    (cobordismFixedBoundary_fullAmbientInclusion D) j₀ j₁ u.map frame.matrix}
  (C : CobordismFixedBoundarySpatialSectionData (F.data b) tube δ planes)

include hBase in
/-- **X1.** At a cross-incoming strip of a member of the family, with a Fredholm original spatial chart, the
family carries the smooth joint weighted section of that chart on the closure of the free region (any margin),
and the joint state-and-parameter derivative is onto. -/
theorem family_jointSection_of_fredholm
    (hFred : C.linearization.IsFredholm)
    (hEnds :
      ((input.val chordStart).1.1.im = 0 ∧
        (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) ∨
      ((output.val chordStart).1.1.im = 0 ∧
        (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im))
    {margin : ℝ} (hMargin : 0 < margin) :
    ∃ (P₀ : HilbertParameters → StripLp (E := Fibre) 4)
      (L : HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
      P₀ b = C.sectionMap 0 ∧
      Nonempty (CobordismFixedBoundaryNormedJointSection u C F.data b P₀ L
        (closure (freeRegion D (bufferedWindow W))) margin) ∧
      Surjective (C.linearization.coprod L) := by
  have hZero (t : ℝ) (x : Target D) : (F.data b).hamiltonian (t, x) = 0 := by
    rw [F.sameHamiltonian b]
    exact hBase t x
  have hH : 0 < 8 * R * horizontalTraceRotation.im :=
    mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  have hu := cobordismFixedBoundary_crossFibre_nonstationary hR
    (bufferedWindow W).incomingProfile P' rest (F.data b) hZero u (by
      intro h
      have he := congrArg Complex.im h
      rcases hEnds with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> rw [hx, hy] at he <;> linarith)
  have hEnd (out : Bool) (t : ChordInterval) :
      ((t : ℝ), (if out then output else input).val t) ∉
        closure (freeRegion D (bufferedWindow W)) := by
    cases out
    · exact family_incoming_chord_protected hBase F b P' rest input t
    · exact family_incoming_chord_protected hBase F b P' rest output t
  exact exists_cobordismFixedBoundary_hilbertJointSection_of_activeRegion u C
    (nondegenerate D) hZero base
    F.normalize F.ambientOpen_isOpen F.normalize_smooth F.inclusion_mem
    F.normalize_inclusion F.baseCoefficient F.base_valid F.base_eq
    F.support F.cutoff F.cutoff_smooth F.radius_pos F.data b
    (fun c ↦ (F.sameHamiltonian c).trans (F.sameHamiltonian b).symm)
    F.jointSmooth F.coefficient rfl
    (freeRegion_closure_isCompact D (bufferedWindow W)) F.cutoff_active F.cutoff_support
    (fun c q hq ↦ F.frozen c q (Or.inr hq)) hEnd hFred hu
    (crossIncoming_free_visit W D (bufferedWindow W).incomingProfile P' rest
      (F.data b) u hZero hEnds) hMargin

end JainFirst.Unconditional.CylindricalRegularity.Cross
