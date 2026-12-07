module

public import JainFirst.Unconditional.TrineCoherentCorrections.Regional

/-!
# Literal native recovery of the one coherent local-S correction family

The same once-selected `TrineCoherentCorrectionFamily` supplies every zero used
here. Its original packet, original restored offset, full tube region, positive
weight, complete outer chords and neck are unchanged. The regional adapter
forgets inverse bounds and slice metadata; it never solves a second equation or
chooses a replacement zero.

For every member of the complete original carrier, at every neck already in the
domain of that family, its literal full tube value satisfies the physical weak
equation. The same physical map is smooth on the closed strip, satisfies the
original equation, and has finite original energy. These facts give one named
native recovery, used unchanged by later convergence and quotient arguments.

Blueprint actions:
* `strip-gluing--trine-coherent-physical-equation`;
* `strip-gluing--trine-coherent-smooth-recovery`;
* `strip-gluing--trine-coherent-finite-energy`.

The statements take the actual coherent family as input. They do not discharge
the separate physical two-phase inverse needed for its existence.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace TrineCoherentCorrectionFamily

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- The literal original compactified tube map evaluated at the selected zero
of `C`, on its unchanged original domain of neck lengths. -/
def physicalMap (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    C(Square, TrineProduct) :=
  (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map (C.correction b ℓ h)

/-- Forgetting to the regional interface does not change the physical map. -/
theorem physicalMap_eq_regionalZero (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    C.physicalMap b ℓ h = (C.regionalZero b ℓ h).physicalMap := rfl

/-- The original full tube value is a weak solution with exponent four on the
closed strip, using the original whole coefficients and retained offset zero. -/
theorem weak_equation (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) :
    let L := (A.branches b).left
    let R := (A.branches b).right
    let I := (A.branches b).inverse
    let background := trineSpatialGluingWholeBackground L.representative R.representative
      L.transport R.transport L.component.background R.component.background ℓ
    let principal := trineSpatialGluingWholePrincipal
      L.representative.map R.representative.map D (A.branches b).splice.chart
      I.left_alignment I.right_alignment
    let residual := trineSpatialGluingWholeResidual
      L.representative.map R.representative.map D (A.branches b).splice.chart
      I.left_alignment I.right_alignment
    IsWeakCauchyRiemannOn 4 JainFirst.Native.StripAnalysis.complexClosedStrip
      (fun z w ↦ principal (background (z.re, z.im), w))
      (fun z w ↦ -residual (background (z.re, z.im), w))
      (fun z ↦ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue
        (C.correction b ℓ h) (z.re, z.im)) := by
  exact (C.regionalZero b ℓ h).weak_equation hδ

/-- The literal selected physical map is smooth on both complete strip edges
and in the interior, at every neck in the original domain of `C`. -/
theorem smooth (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap (C.physicalMap b ℓ h)) Floer.closedStrip := by
  exact (C.regionalZero b ℓ h).smooth hδ'

/-- The same literal map satisfies the original physical equation at every
interior point. No weak-equation or regularity premise is added. -/
theorem physicalMap_equation (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    ∀ z ∈ Floer.openStrip, stripResidual D (C.physicalMap b ℓ h) z = 0 := by
  exact (C.regionalZero b ℓ h).physicalMap_equation hδ'

/-- Integrability of the original energy density of the same selected map,
with no later-neck or smaller-radius restriction. -/
theorem finiteEnergy (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    IntegrableOn (stripDensity D (C.physicalMap b ℓ h)) Floer.openStrip := by
  exact (C.regionalZero b ℓ h).finiteEnergy hδ'

/-- One named native recovery of the literal zero of the coherent family.
All subsequent consumers use this same recovery. -/
def nativeStrip (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) : Strip D b.1 b.2.1 :=
  (C.regionalZero b ℓ h).nativeStrip hδ'

/-- Native recovery is literal equality on the whole compactified square. -/
@[simp] theorem nativeStrip_map (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    (C.nativeStrip hδ' b ℓ h).map = C.physicalMap b ℓ h := rfl

/-- The recovered map is the original packet at the original selected state. -/
theorem nativeStrip_map_original (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    (C.nativeStrip hδ' b ℓ h).map =
      (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map (C.correction b ℓ h) := rfl

/-- The full original output chord is retained, including its endpoint values. -/
theorem physicalMap_at_output (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) (t : ChordInterval) :
    C.physicalMap b ℓ h (chordStart, t) = b.2.1.val t := by
  exact (C.regionalZero b ℓ h).physicalMap_at_output t

/-- The full original input chord is retained, including its endpoint values. -/
theorem physicalMap_at_input (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) (t : ChordInterval) :
    C.physicalMap b ℓ h (chordFinish, t) = b.1.val t := by
  exact (C.regionalZero b ℓ h).physicalMap_at_input t

/-- Both original brane conditions hold along the complete compactified edges. -/
theorem physicalMap_boundary (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) (side : Bool) (c : ChordInterval) :
    C.physicalMap b ℓ h (c, if side then chordFinish else chordStart) ∈
      stripLabels globalTrine globalEquators side := by
  exact (C.regionalZero b ℓ h).physicalMap_boundary hδ side c

/-- Existence of the native recovery of each actual coherent zero, with its
literal original map; no native-strip input or new zero selection is used. -/
theorem exists_nativeStrip (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    ∃ g : Strip D b.1 b.2.1, g.map = C.physicalMap b ℓ h :=
  ⟨C.nativeStrip hδ' b ℓ h, rfl⟩

/-- Any other native representation of this literal map is the same strip. -/
theorem nativeStrip_eq_of_map_eq (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) (g : Strip D b.1 b.2.1)
    (hg : g.map = C.physicalMap b ℓ h) : C.nativeStrip hδ' b ℓ h = g := by
  exact (C.regionalZero b ℓ h).nativeStrip_eq_of_map_eq hδ' g hg

/-- The complete-carrier regional consumer uses the very same native recovery
as this module. The positive rate only certifies its original decay envelope. -/
theorem toRegionalFamily_recoveredStrip_eq_nativeStrip (hrate : 0 < rate) (hδ' : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    (C.toRegionalFamily hrate).recoveredStrip hδ' b ℓ h = C.nativeStrip hδ' b ℓ h := rfl

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
