module

public import JainFirst.Unconditional.TrineCoherentCorrections.Interfaces
public import JainFirst.Floer.CompactStripShift

/-!
# Exact physical phase equations for the same coherent trine corrections

The two phase constraints of the coherent correction family are constraints
on the actual nonlinear physical maps.  The original full-region pullbacks
identify them exactly with the two source functionals.  Thus their values
vanish at the original shifts `ℓ` and `-ℓ`, at every neck in the domain of
the same family, without a new correction, packet, phase or neck choice.

The translation lemmas record the sign convention explicitly:
`shiftedPhysicalMap a m (s,t) = m(s-a,t)`, whereas `compactStripShift b`
uses `m(s+b,t)`.  They transport these exact equations through literal map
equalities.  No uniqueness of a phase root or of a gluing parameter is
asserted here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer

set_option autoImplicit false

/-- The two original map-shift conventions have opposite signs. -/
theorem shiftedPhysicalMap_compactStripShift {M : Type*} [MetricSpace M]
    (a b : ℝ) (m : C(ChordInterval × ChordInterval, M)) :
    shiftedPhysicalMap a (compactStripShift b m) = shiftedPhysicalMap (a - b) m := by
  ext z
  change stripMap (compactStripShift b m) (z - (a, 0)) =
    stripMap m (z - (a - b, 0))
  rw [stripMap_compactStripShift]
  apply congrArg (stripMap m)
  apply Prod.ext
  · change z.1 - a + b = z.1 - (a - b)
    ring
  · simp

/-- A literal translating equality transports every physical observation,
including the retained component phases, at its exact relative shift. -/
theorem shiftedPhysicalMap_eq_of_translation {M : Type*} [MetricSpace M]
    {u v : C(ChordInterval × ChordInterval, M)} {b : ℝ}
    (h : u = compactStripShift b v) (a : ℝ) :
    shiftedPhysicalMap a u = shiftedPhysicalMap (a - b) v := by
  rw [h, shiftedPhysicalMap_compactStripShift]

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace TrineCoherentCorrectionFamily

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- The selected correction belongs to the same two physical phase
kernels because the selected inverse has exactly that range. -/
theorem correction_mem_twoPhaseSlice (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) :
    C.correction b ℓ h ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ :=
  (C.inverse_range b ℓ h).le (C.correction_range b ℓ h)

/-- The left physical observation is admissible and exactly zero on the
literal map of the original packet at the same coherent correction. -/
theorem left_physicalPhase_equation (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) :
    shiftedPhysicalMap ℓ
        ((originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map
          (C.correction b ℓ h)) ∈ (Csl b).left.domain ∧
      (Csl b).left.phase (shiftedPhysicalMap ℓ
        ((originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map
          (C.correction b ℓ h))) = 0 := by
  obtain ⟨hDomain, hPhase⟩ := (Csl b).pullback_left ℓ ((C.slice_neck_le b).trans h)
    (originalPacket A b ℓ (C.original_neck_le.trans h)) (C.correction b ℓ h)
    (C.correction_region b ℓ h)
  have hSlice := C.correction_mem_twoPhaseSlice b ℓ h
  exact ⟨hDomain, hPhase.trans hSlice.1⟩

/-- The right physical observation is admissible and exactly zero on
that same map, with its original opposite component shift. -/
theorem right_physicalPhase_equation (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) :
    shiftedPhysicalMap (-ℓ)
        ((originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map
          (C.correction b ℓ h)) ∈ (Csl b).right.domain ∧
      (Csl b).right.phase (shiftedPhysicalMap (-ℓ)
        ((originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map
          (C.correction b ℓ h))) = 0 := by
  obtain ⟨hDomain, hPhase⟩ := (Csl b).pullback_right ℓ ((C.slice_neck_le b).trans h)
    (originalPacket A b ℓ (C.original_neck_le.trans h)) (C.correction b ℓ h)
    (C.correction_region b ℓ h)
  have hSlice := C.correction_mem_twoPhaseSlice b ℓ h
  exact ⟨hDomain, hPhase.trans hSlice.2⟩

/-- Every supplied literal recovery of the original physical map has
both exact component phase equations.  No recovery is chosen here. -/
theorem physicalPhase_equations_of_map_eq (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) (m : C(ChordInterval × ChordInterval, TrineProduct))
    (hm : m = (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map
      (C.correction b ℓ h)) :
    (shiftedPhysicalMap ℓ m ∈ (Csl b).left.domain ∧
      (Csl b).left.phase (shiftedPhysicalMap ℓ m) = 0) ∧
    (shiftedPhysicalMap (-ℓ) m ∈ (Csl b).right.domain ∧
      (Csl b).right.phase (shiftedPhysicalMap (-ℓ) m) = 0) := by
  subst m
  exact ⟨C.left_physicalPhase_equation b ℓ h, C.right_physicalPhase_equation b ℓ h⟩

/-- A translating equality with the same coherent physical map gives
the exact two transported phase zeros.  The shift is arbitrary; no
small-shift or root-uniqueness premise is hidden in this identity. -/
theorem physicalPhase_equations_of_translation (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) (m : C(ChordInterval × ChordInterval, TrineProduct))
    (a : ℝ)
    (hm : (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map
      (C.correction b ℓ h) = compactStripShift a m) :
    (shiftedPhysicalMap (ℓ - a) m ∈ (Csl b).left.domain ∧
      (Csl b).left.phase (shiftedPhysicalMap (ℓ - a) m) = 0) ∧
    (shiftedPhysicalMap (-ℓ - a) m ∈ (Csl b).right.domain ∧
      (Csl b).right.phase (shiftedPhysicalMap (-ℓ - a) m) = 0) := by
  have hLeft := C.left_physicalPhase_equation b ℓ h
  have hRight := C.right_physicalPhase_equation b ℓ h
  rw [hm, shiftedPhysicalMap_compactStripShift] at hLeft hRight
  exact ⟨hLeft, hRight⟩

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
