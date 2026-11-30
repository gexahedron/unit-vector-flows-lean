module

public import JainFirst.PaperFaithful.Pearl.MixedPSSSolutionReadback
public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.Floer.PolygonNativeFilling
public import JainFirst.Floer.ChordReversalChains
import JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.PaperFaithful.Pearl.MixedPSSPerturbationData
import all JainFirst.PaperFaithful.Pearl.MixedPSSEndCharts

/-! The physical chord of a mixed cap is a chord of the selected pair.
The built-in arity-zero negative chart stores the reversed path when the
physical end is positive. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl.MixedPSS

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Chord paths in the stored negative coordinate of a once-punctured disc. -/
@[expose] def storedChordPaths {M : Type} [TopologicalSpace M]
    (out : Bool) (γ : C(ChordInterval, M)) : Fin 1 → C(ChordInterval, M) :=
  fun _ ↦ if out then γ else reverseChord γ

section Geometry

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  (d : PolygonDomain 0) (out : Bool) (P : StripData form) (hJ : form.Compatible J)
  (S : Set M) (g : HamiltonianChord P S S)

/-- The original mixed equation with the actual selected Hamiltonian chord. -/
abbrev Solution :=
  Polygon (mixedPSSPolygonData d out P hJ) (fun _ ↦ S) (storedChordPaths out g.val)

/-- The original solution with its actual continuous expansion across the chord. -/
abbrev FilledSolution :=
  FilledPolygon (explicitPolygonExpansion (mixedPSSPolygonData d out P hJ))
    (fun _ ↦ S) (storedChordPaths out g.val)

/-- The attachment evaluation lives on the same Lagrangian as the physical chord ends. -/
def attachment (u : Solution d out P hJ S g) : S :=
  ⟨u.toFun (-d.puncture 0), u.onSide 0 (mixedPSSAttachmentPoint_mem_side d)⟩

/-- The antipodal attachment in the actual punctured surface. -/
def attachmentPoint : d.surface :=
  ⟨-d.puncture 0, d.side_subset_surface 0 (mixedPSSAttachmentPoint_mem_side d)⟩

/-- A closed selected brane gives the actual continuous filling of each
original mixed solution, with exactly that solution. -/
theorem exists_filled (hS : IsClosed S) (u : Solution d out P hJ S g) :
    ∃ v : FilledSolution d out P hJ S g, v.solution = u :=
  u.exists_filled (explicitPolygonExpansion (mixedPSSPolygonData d out P hJ)) (fun _ ↦ hS)

/-- The filled map at the genuine expanded marked point reads the original evaluation. -/
theorem filled_attachment (u : FilledSolution d out P hJ S g) :
    u.map ((explicitPolygonExpansion (mixedPSSPolygonData d out P hJ)).embed (attachmentPoint d)) =
      (attachment d out P hJ S g u.solution : M) :=
  u.map_eq _

/-- The full end interval reads the selected chord in its original physical time. -/
theorem filled_physical_end (u : FilledSolution d out P hJ S g) (t : ChordInterval) :
    u.map ((explicitPolygonExpansion (mixedPSSPolygonData d out P hJ)).endBoundary
        0 (if out then unitInterval.symm t else t)) = g.val t := by
  let A := explicitPolygonExpansion (mixedPSSPolygonData d out P hJ)
  change u.map (boundaryInclusion (boundaryArc (A.beginAngle 0) (A.endAngle 0)
    (if out then unitInterval.symm t else t))) = _
  rw [u.map_end, ite_eq_left rfl]
  have ht (r : ChordInterval) : chordParameter (1 - (r : ℝ)) = unitInterval.symm r :=
    projIcc_of_mem zero_le_one (unitInterval.symm r).property
  rw [ht]
  cases out <;> simp [storedChordPaths, reverseChord_apply, unitInterval.symm_symm]

/-- The original map converges to the selected chord in the physical half-strip,
including uniform convergence at both boundary times. -/
theorem solution_physical_asymptotic (u : Solution d out P hJ S g) :
    TendstoUniformlyOn (fun s (t : ChordInterval) ↦ u.toFun (mixedPSSEndChart d out (s, t)))
      g.val (endFilter out) univ := by
  have h := u.asymptotic 0
  rw [mixedPSSPolygonData_endChart_toFun, show decide ((0 : Fin 1) = 0) = true by simp] at h
  cases out
  · rw [show endFilter false = atTop from rfl, Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hLim := (Metric.tendstoUniformlyOn_iff.mp h) ε hε
    filter_upwards [tendsto_neg_atTop_atBot.eventually hLim] with s hs t _
    simpa only [storedChordPaths, Bool.false_eq_true, ↓reduceIte, reverseChord_apply,
      unitInterval.symm_symm, unitInterval.coe_symm_eq, mixedPSSEndChart_positive,
      mixedPSSEndChart_negative, Function.comp_apply,
      V4.halfStripReflection_apply] using hs (unitInterval.symm t) (mem_univ _)
  · simpa only [storedChordPaths, ↓reduceIte] using h

end Geometry

end JainFirst.PaperFaithful.Pearl.MixedPSS
