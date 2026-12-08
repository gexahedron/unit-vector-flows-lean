module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphGauge
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all JainFirst.Floer.StripDomain

/-! The finite-neck homotopy has the original round-trip lower track, not
an ordinary one-way boundary track. Its source-product gauge uses exactly
that clock and the same linear transverse taper as the physical charts.
Both original boundary labels are read back literally. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Pairwise
  NativeCylindricalSelectedComparison NativeRelativeContinuationMoving
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)

/-- Smooth physical extension of the original finite-neck tapered clock.
The round-trip clock is the difference of the two translated cutoffs. -/
def finiteNeckClockExtended (forward : Bool) (T : ℝ) (z : R2) : ℝ :=
  (1-z.2) * compactClock forward T (stripParameter z.1)

theorem finiteNeckClockExtended_jointSmooth (forward : Bool) :
    ContDiff ℝ ∞ (fun q : ℝ × R2 ↦ finiteNeckClockExtended forward q.1 q.2) := by
  exact (contDiff_const.sub contDiff_snd.snd).mul
    ((contDiff_compactClock_stripParameter forward).comp
      (contDiff_fst.prodMk contDiff_snd.fst))

theorem finiteNeckClockExtended_smooth (forward : Bool) (T : ℝ) :
    ContDiff ℝ ∞ (finiteNeckClockExtended forward T) :=
  (finiteNeckClockExtended_jointSmooth forward).comp (contDiff_const.prodMk contDiff_id)

/-- Agreement with the actual compactified physical taper on the whole
closed strip, including both boundary edges. -/
theorem finiteNeckClockExtended_on_strip (forward : Bool) (T : ℝ)
    {z : R2} (hz : z ∈ closedStrip) :
    finiteNeckClockExtended forward T z =
      (1-(chordParameter z.2 : ℝ)) * compactClock forward T (stripParameter z.1) := by
  have ht := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  change (1-z.2) * _ = _
  rw [ht]

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (forward : Bool) (T : ℝ) {F : Type} [Fintype F]

local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ,ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ,R2)
local notation "Ig" => ModelWithCorners.prod Ib I

/-- The actual finite-neck graph gauge leaves the source unchanged and
uses the original round-trip motion only in the planar target factor. -/
def finiteNeckGraphGauge : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M) where
  toFun p := (p.1,planarGaugeMotion W (finiteNeckClockExtended forward T p.1) p.2)
  invFun p := (p.1,planarGaugeMotion W (-finiteNeckClockExtended forward T p.1) p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    change planarGaugeMotion W (-finiteNeckClockExtended forward T p.1)
      (planarGaugeMotion W (finiteNeckClockExtended forward T p.1) p.2) = p.2
    rw [planarGaugeMotion_add,neg_add_cancel,planarGaugeMotion_zero]
  right_inv p := by
    apply Prod.ext
    · rfl
    change planarGaugeMotion W (finiteNeckClockExtended forward T p.1)
      (planarGaugeMotion W (-finiteNeckClockExtended forward T p.1) p.2) = p.2
    rw [planarGaugeMotion_add,add_neg_cancel,planarGaugeMotion_zero]
  contMDiff_toFun := contMDiff_fst.prodMk ((contMDiff_planarGaugeMotion W).comp
    (((finiteNeckClockExtended_smooth forward T).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_planarGaugeMotion W).comp
    (((finiteNeckClockExtended_smooth forward T).neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

/-- The source has not been translated, stretched, or recompactified. -/
theorem finiteNeckGraphGauge_first (p : R2 × M) :
    (finiteNeckGraphGauge W forward T p).1 = p.1 := rfl

def finiteNeckInverseGraph (v : R2 → M) : R2 → R2 × M :=
  fun z ↦ (finiteNeckGraphGauge W forward T).symm (z,v z)

theorem finiteNeckInverseGraph_smooth {v : R2 → M} {S : Set R2}
    (hv : ContMDiffOn Ib I ∞ v S) :
    ContMDiffOn Ib Ig ∞ (finiteNeckInverseGraph W forward T v) S :=
  (finiteNeckGraphGauge W forward T).symm.contMDiff.comp_contMDiffOn
    (contMDiff_id.contMDiffOn.prodMk hv)

theorem finiteNeckInverseGraph_recover (v : R2 → M) (z : R2) :
    finiteNeckGraphGauge W forward T (finiteNeckInverseGraph W forward T v z) = (z,v z) :=
  (finiteNeckGraphGauge W forward T).apply_symm_apply _

omit [Fintype F] in
/-- The full fibre shear realizes the exact round-trip intermediate
profile, with no change to any compact target coordinate. -/
theorem finiteNeck_planarGaugeMotion_lower_iff (c : ChordInterval) (x : M)
    (K : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))) :
    planarGaugeMotion W (compactClock forward T c) x ∈
        cobordismFixedBoundaryLower (profile W forward T c) K ↔
      x ∈ cobordismFixedBoundaryLower W.outgoingProfile K := by
  change (cylindricalTestComplexShear W.C W.H (compactClock forward T c) x.1.1 ∈
      range (cobordismFixedPlanarParam (profile W forward T c)) ∧ (x.1.2,x.2) ∈ K) ↔
    (x.1.1 ∈ range (cobordismFixedPlanarParam W.outgoingProfile) ∧ (x.1.2,x.2) ∈ K)
  constructor
  · rintro ⟨⟨a,ha⟩,hx⟩
    refine ⟨⟨a,?_⟩,hx⟩
    apply (cylindricalTestComplexShearHomeomorph W.C W.H (compactClock forward T c)).injective
    exact (profile_eq_shear W forward T c a).trans ha
  · rintro ⟨⟨a,ha⟩,hx⟩
    exact ⟨⟨a,(profile_eq_shear W forward T c a).symm.trans
      (congrArg (cylindricalTestComplexShear W.C W.H (compactClock forward T c)) ha)⟩,hx⟩

/-- Exact forward readback of the finite-neck lower label. -/
theorem finiteNeckGraphGauge_lower_membership
    (K : Set ((UnitSphere × UnitSphere) × (F → UnitSphere)))
    {z : R2} (hz : z.2 = 0) (x : M) :
    (finiteNeckGraphGauge W forward T (z,x)).2 ∈
      cobordismFixedBoundaryLower (profile W forward T (stripParameter z.1)) K ↔
      x ∈ cobordismFixedBoundaryLower W.outgoingProfile K := by
  change planarGaugeMotion W (finiteNeckClockExtended forward T z) x ∈ _ ↔ _
  rw [show finiteNeckClockExtended forward T z = compactClock forward T (stripParameter z.1)
    by simp [finiteNeckClockExtended,hz]]
  exact finiteNeck_planarGaugeMotion_lower_iff W forward T (stripParameter z.1) x K

/-- The upper edge is fixed pointwise by the same full graph gauge. -/
theorem finiteNeckGraphGauge_upper_value {z : R2} (hz : z.2 = 1) (x : M) :
    (finiteNeckGraphGauge W forward T (z,x)).2 = x := by
  change planarGaugeMotion W (finiteNeckClockExtended forward T z) x = x
  simp [finiteNeckClockExtended,hz]

/-- The apparent fixed lower label is the exact inverse image of the
original round-trip track, not a new boundary assumption. -/
theorem finiteNeckInverseGraph_lower {v : R2 → M} {z : R2} (hz : z.2 = 0)
    {K : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    (hLower : v z ∈ cobordismFixedBoundaryLower
      (profile W forward T (stripParameter z.1)) K) :
    finiteNeckInverseGraph W forward T v z ∈
      {q : R2 | q.2 = 0} ×ˢ cobordismFixedBoundaryLower W.outgoingProfile K := by
  refine ⟨hz,?_⟩
  apply (finiteNeck_planarGaugeMotion_lower_iff W forward T (stripParameter z.1) _ K).mp
  change planarGaugeMotion W (compactClock forward T (stripParameter z.1))
    (planarGaugeMotion W (-finiteNeckClockExtended forward T z) (v z)) ∈ _
  have he : finiteNeckClockExtended forward T z = compactClock forward T (stripParameter z.1) := by
    simp only [finiteNeckClockExtended,hz,sub_zero,one_mul]
  rw [he,planarGaugeMotion_add,add_neg_cancel,planarGaugeMotion_zero]
  exact hLower

/-- The upper edge is pointwise identical to the original physical upper
edge, for both orientations and every finite neck. -/
theorem finiteNeckInverseGraph_upper {v : R2 → M} {z : R2} (hz : z.2 = 1) :
    finiteNeckInverseGraph W forward T v z = (z,v z) := by
  change (z,planarGaugeMotion W (-finiteNeckClockExtended forward T z) (v z)) = _
  simp [finiteNeckClockExtended,hz]

/-- Local exact equation readback uses the unchanged finite-neck datum,
including its complete selected Hamiltonian and all relative parameters. -/
theorem finiteNeckInverseGraph_equation {form : SmoothTwoForm I M}
    (hf : form.IsNondegenerate) {D : ContinuationData form} {v : R2 → M} {z : R2}
    (hv : MDifferentiableAt Ib I v z) (hEq : LocalContinuationEquation D v z) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((SmoothAlmostComplexStructure.pullback (finiteNeckGraphGauge W forward T)
          (continuationPhysicalGraphACS hf D)).almostComplexStructureAt
        (finiteNeckInverseGraph W forward T v z))
      (mfderiv Ib Ig (finiteNeckInverseGraph W forward T v) z).toLinearMap :=
  local_gauged_graph_equation (finiteNeckGraphGauge W forward T) hf hv hEq

/-- Compact confinement is transported by the same smooth inverse gauge;
no additional cutoff in the physical target is imposed. -/
theorem finiteNeckInverseGraph_compact {A : Set R2} (hA : IsCompact A)
    {K : Set M} (hK : IsCompact K) :
    IsCompact ((finiteNeckGraphGauge (F := F) W forward T).symm '' (A ×ˢ K)) :=
  (hA.prod hK).image (finiteNeckGraphGauge W forward T).symm.contMDiff.continuous

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphGauge

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeckInverseGraph_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeckInverseGraph_lower

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeckInverseGraph_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeckInverseGraph_upper

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeckInverseGraph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeckInverseGraph_equation

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphGauge_lower_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphGauge_lower_membership

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphGauge_upper_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphGauge_upper_value
