module

public import JainFirst.Pairwise.TrineConstantSection
public import JainFirst.Pairwise.TrineConstantTubeGeometry
public import JainFirst.Pairwise.TrineConstantOperator
public import JainFirst.Pairwise.TrineArcComplexCoordinates
import all JainFirst.Pairwise.TrineConstantSection

/-! Native constant-chord regularity with the genuine nonlinear section and exact weighted inverse. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2
open Native.StripAnalysis (stripPiPlanes)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

/-- The actual constant-chord jet splits into the constant tangent potential
and the two normal Cauchy--Riemann blocks with the original trace planes. -/
theorem trineConstantComplexCoordinates_jet (a : ℝ) (v ds dt : Fibre) (i : Fin 3) :
    trineArcComplexCoordinates
      (ds + trineArcPrincipal dt + a • trineArcTangentPart v) i =
      trineConstantScalarJet a i
        (trineArcComplexCoordinates v i, trineArcComplexCoordinates ds i,
          trineArcComplexCoordinates dt i) := by
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, trineConstantScalarJet]
  fin_cases i <;> apply Complex.ext <;>
    simp [trineArcComplexCoordinates_apply, Complex.mul_re, Complex.mul_im]

section Constant

variable (other input : Bool) (ε δ : ℝ) (hδ : 0 ≤ δ)

local notation "T" => trineConstantSpatialStripTube other input δ hδ
local notation "c" => trineConstantSectionChart other input ε δ hδ
local notation "D" => trineConstantLinearization other input ε δ hδ
local notation "x" => globalArcChord other ε input

/-- The fixed local native continuation chart is realized by the actual
stationary strip, its geometric residual and both native brane tangents. -/
theorem trineConstantSectionChart_realized (hδpos : 0 < δ) :
    (c).SectionRealized (globalData ε) x x (trineArcBrane false) (trineArcBrane true) := by
  exact (T).spatialSectionChart_realized_of_residual
    (BoundedContinuousFunction.const Point (trineConstantAngle input)) univ isOpen_univ
    (fun _ : ℝ × Fibre ↦ trineArcPrincipal) (trineArcDisplacement ε) contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (globalData ε) x x
    (trineArcBrane false) (trineArcBrane true)
    (trineArcBrane_support false) (trineArcBrane_support true) hδpos
    (subset_univ _)
    (trineConstantSectionChart_core_residual other input ε δ hδ)
    (fun b hb s v ↦ trineConstantSpatialStripTube_frame_mem_tangentAt other input δ hδ
      false b ((T).core_subset_region hb) s v)
    (fun b hb s v ↦ trineConstantSpatialStripTube_frame_mem_tangentAt other input δ hδ
      true b ((T).core_subset_region hb) s v)
    (exists_trineConstantSpatialStripTube_frameBounds other input δ hδ)

/-- At every small nonnegative weight, the derivative of the actual native
constant-chord section has a bounded inverse and Fredholm index zero. -/
theorem trineConstantLinearization_regular (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi)
    (hsmall : δ < ε) : (D).IsInvertible ∧ (D).index = 0 := by
  have hmaps : ∀ side s, MapsTo trineArcComplexCoordinates (trineArcPlanes side s)
      (stripPiPlanes trineArcScalarPlanes side s) :=
    fun side s v hv ↦ (trineArcComplexCoordinates_mem_planes side s v).2 hv
  have hmaps' : ∀ side s, MapsTo trineArcComplexCoordinates.symm
      (stripPiPlanes trineArcScalarPlanes side s) (trineArcPlanes side s) := by
    intro side s v hv
    apply (trineArcComplexCoordinates_mem_planes side s (trineArcComplexCoordinates.symm v)).1
    change trineArcComplexCoordinates (trineArcComplexCoordinates.symm v) ∈
      (stripPiPlanes trineArcScalarPlanes side s : Set (Fin 3 → ℂ))
    rw [trineArcComplexCoordinates.apply_symm_apply]
    exact hv
  have ha : |trineConstantPotential ε input| = ε := by
    rw [abs_trineConstantPotential, abs_of_pos hε]
  exact trineConstant_regular (a := trineConstantPotential ε input) hδ (by simpa only [ha] using hπ) (by simpa only [ha] using hsmall)
    trineArcComplexCoordinates trineArcPlanes hmaps hmaps' (D) (by
      intro b
      filter_upwards [trineConstantLinearization_ae other input ε δ hδ b] with w hw i
      change (D) b w = _ at hw
      rw [hw]
      exact trineConstantComplexCoordinates_jet (trineConstantPotential ε input)
        (b.val w).1 (b.val w).2.1 (b.val w).2.2 i)

end Constant

/-- One positive weight threshold works for all four prescribed native chords.
The conclusion identifies the genuine nonlinear derivative and its full native
realization, rather than a model operator supplied as a hypothesis. -/
theorem exists_trineConstantLinearization_regular {ε : ℝ} (hε : 0 < ε)
    (hπ : 2 * ε ≤ Real.pi) :
    ∃ η > 0, ∀ (δ : ℝ) (hδ : 0 ≤ δ), δ < η → ∀ other input : Bool,
      let c := trineConstantSectionChart other input ε δ hδ
      let D := trineConstantLinearization other input ε δ hδ
      c.map 0 = (chordStationaryStrip (globalData ε) (globalArcChord other ε input)).map ∧
        (0 < δ → c.SectionRealized (globalData ε) (globalArcChord other ε input)
          (globalArcChord other ε input) (trineArcBrane false) (trineArcBrane true)) ∧
        c.sectionMap 0 = 0 ∧ HasFDerivAt c.sectionMap D 0 ∧
        D.IsInvertible ∧ D.IsFredholm ∧ Surjective D ∧ D.index = 0 := by
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hsmall other input c D
  obtain ⟨hInv, hIndex⟩ := trineConstantLinearization_regular other input ε δ hδ hε hπ hsmall
  exact ⟨trineConstantSectionChart_map_zero other input ε δ hδ,
    trineConstantSectionChart_realized other input ε δ hδ,
    trineConstantSectionChart_sectionMap_zero other input ε δ hδ,
    trineConstantSectionChart_hasFDerivAt_zero other input ε δ hδ,
    hInv, hInv.isFredholm, hInv.bijective.surjective, hIndex⟩

end JainFirst.Pairwise.TrineAmbient
