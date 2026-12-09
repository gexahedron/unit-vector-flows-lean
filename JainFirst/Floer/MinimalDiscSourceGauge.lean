module

public import JainFirst.J0MarkedSourceSlice
public import JainFirst.Floer.MinimalDiscSimpleAction
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.StableExtractionReparametrize

/-!
# Genuine source normalization for nonconstant discs with an axial coordinate

The coordinate detects a unique interior contact and, in the unmarked case,
a unique boundary point on the positive real ray. The actual source
automorphism sends those points to zero and one without changing the
holomorphic equation, the full relative class or the quotient orbit.
The normalizing conditions distinguish complete closed-source maps.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2700000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {L : Set M}
  {J : SmoothAlmostComplexStructure I M} {B : DiscClass L}

/-- An observable detects exactly one contact on the entire closed source. -/
def Disc.HasAxialCentre (u : Disc I L) (axial : M → ℂ) (a : ℂ) : Prop :=
  ∀ z ∈ closedDisc, axial (u z) = 0 ↔ z = a

/-- The selected phase is the unique positive real boundary value of the
observable; negativity on the antipodal ray is not a second gauge point. -/
def Disc.HasAxialPhase (u : Disc I L) (axial : M → ℂ) (w : ℂ) : Prop :=
  ∀ z ∈ discBoundary, ((axial (u z)).im = 0 ∧ 0 < (axial (u z)).re) ↔ z = w

omit [IsManifold I ∞ M] in
theorem Disc.HasAxialCentre.reparametrize_symm {u : Disc I L} {axial : M → ℂ}
    {a : ℂ} (ha : a ∈ closedDisc) (hc : u.HasAxialCentre axial a)
    (f : DiscAutomorphism) :
    (u.reparametrize f.symm).HasAxialCentre axial (f.toFun a) := by
  intro z hz
  change axial (u (f.invFun z)) = 0 ↔ z = f.toFun a
  rw [hc _ (f.mapsTo_closed_inv hz)]
  constructor
  · intro h
    simpa only [f.inverse.2 hz] using congrArg f.toFun h
  · rintro rfl
    exact f.inverse.1 ha

omit [IsManifold I ∞ M] in
theorem Disc.HasAxialPhase.reparametrize_symm {u : Disc I L} {axial : M → ℂ}
    {w : ℂ} (hw : w ∈ discBoundary) (hc : u.HasAxialPhase axial w)
    (f : DiscAutomorphism) :
    (u.reparametrize f.symm).HasAxialPhase axial (f.toFun w) := by
  intro z hz
  change ((axial (u (f.invFun z))).im = 0 ∧ 0 < (axial (u (f.invFun z))).re) ↔ z = f.toFun w
  rw [hc _ (f.boundary_inv hz)]
  constructor
  · intro h
    simpa only [f.inverse.2 (sphere_subset_closedBall hz)] using congrArg f.toFun h
  · rintro rfl
    exact f.inverse.1 (sphere_subset_closedBall hw)

private def gaugeMark : Fin 1 ↪ discBoundary :=
  ⟨fun _ ↦ ⟨1, by simp⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩

omit [IsManifold I ∞ M] in
private theorem eqOn_of_centre_and_fixed_one {u v : Disc I L} {axial : M → ℂ}
    (hu : u.HasAxialCentre axial 0) (hv : v.HasAxialCentre axial 0)
    (f : DiscAutomorphism) (he : EqOn u (v ∘ f.toFun) closedDisc)
    (hfix : f.toFun 1 = 1) : EqOn u v closedDisc := by
  have h0 : (0 : ℂ) ∈ closedDisc := by simp
  have h0u := (hu 0 h0).2 rfl
  have h0v : axial (v (f.toFun 0)) = 0 := (congrArg axial (he h0)).symm.trans h0u
  have hf0 : f.toFun 0 = 0 := (hv _ (f.mapsTo_closed h0)).1 h0v
  have hid := f.eqOn_id_of_fixes_zero_one hf0 hfix
  intro z hz
  exact (he hz).trans (congrArg v.toFun (hid hz))

/-- The actual marked source orbit admits a normalized representative whenever
its affine coordinate has one interior contact. The theorem is independent
of the almost-complex structure and of the integral class. -/
theorem exists_axially_normalized_oneMarkedDisc (u : MarkedDisc (L := L) J 1 B)
    (axial : M → ℂ) (a : Complex.UnitDisc) (hu : u.map.val.HasAxialCentre axial a) :
    ∃ v : MarkedDisc (L := L) J 1 B,
      (v.mark 0 : ℂ) = 1 ∧ v.map.val.HasAxialCentre axial 0 ∧ u.Reparametrized v := by
  let f := DiscAutomorphism.markedNormalization a (u.mark 0)
  have hc : (a : ℂ) ∈ closedDisc := mem_closedBall_zero_iff.2 a.norm_lt_one.le
  let v : MarkedDisc (L := L) J 1 B :=
    ⟨u.map.reparametrize f.symm,
      by
        change (u.map.val.reparametrize f.symm).relClass = B
        rw [Disc.relClass_reparametrize, u.class_eq],
      gaugeMark⟩
  have hV : v.map.val.HasAxialCentre axial 0 := by
    change (u.map.val.reparametrize f.symm).HasAxialCentre axial 0
    rw [← DiscAutomorphism.markedNormalization_center a (u.mark 0)]
    exact hu.reparametrize_symm hc f
  refine ⟨v, rfl, hV, f, ?_, ?_⟩
  · intro z hz
    change u.map.val z = u.map.val (f.invFun (f.toFun z))
    rw [f.inverse.1 hz]
  · intro i
    fin_cases i
    exact DiscAutomorphism.markedNormalization_mark a (u.mark 0)

/-- On the marked source gauge the actual conformal quotient is equality of
the full closed-disc maps, not equality of off-disc function encodings. -/
theorem oneMarkedDisc_quotient_eq_iff_eqOn_of_axialCentre
    (u v : MarkedDisc (L := L) J 1 B) (axial : M → ℂ)
    (hu : u.map.val.HasAxialCentre axial 0) (hv : v.map.val.HasAxialCentre axial 0)
    (hu₁ : (u.mark 0 : ℂ) = 1) (hv₁ : (v.mark 0 : ℂ) = 1) :
    (Quotient.mk _ u : DiscModuli (L := L) J 1 B) = Quotient.mk _ v ↔
      EqOn u.map.val v.map.val closedDisc := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨f, he, hm⟩
    have hfix := hm 0
    rw [hu₁, hv₁] at hfix
    exact eqOn_of_centre_and_fixed_one hu hv f he hfix
  · intro he
    refine ⟨DiscAutomorphism.refl, he, ?_⟩
    intro i
    fin_cases i
    change (u.mark 0 : ℂ) = (v.mark 0 : ℂ)
    rw [hu₁, hv₁]

/-- On an unmarked orbit the unique positive boundary phase fixes the last
source rotation, by the very same actual conformal normalization. -/
theorem exists_axially_normalized_unmarkedDisc (u : MarkedDisc (L := L) J 0 B)
    (axial : M → ℂ) (a : Complex.UnitDisc) (w : discBoundary)
    (hu : u.map.val.HasAxialCentre axial a) (hw : u.map.val.HasAxialPhase axial w) :
    ∃ v : MarkedDisc (L := L) J 0 B, v.map.val.HasAxialCentre axial 0 ∧
      v.map.val.HasAxialPhase axial 1 ∧ u.Reparametrized v := by
  let f := DiscAutomorphism.markedNormalization a w
  let v : MarkedDisc (L := L) J 0 B :=
    ⟨u.map.reparametrize f.symm,
      by
        change (u.map.val.reparametrize f.symm).relClass = B
        rw [Disc.relClass_reparametrize, u.class_eq],
      u.mark⟩
  have hc : (a : ℂ) ∈ closedDisc := mem_closedBall_zero_iff.2 a.norm_lt_one.le
  have hC : v.map.val.HasAxialCentre axial 0 := by
    change (u.map.val.reparametrize f.symm).HasAxialCentre axial 0
    rw [← DiscAutomorphism.markedNormalization_center a w]
    exact hu.reparametrize_symm hc f
  have hW : v.map.val.HasAxialPhase axial 1 := by
    change (u.map.val.reparametrize f.symm).HasAxialPhase axial 1
    rw [← DiscAutomorphism.markedNormalization_mark a w]
    exact hw.reparametrize_symm w.property f
  refine ⟨v, hC, hW, f, ?_, fun i ↦ i.elim0⟩
  intro z hz
  change u.map.val z = u.map.val (f.invFun (f.toFun z))
  rw [f.inverse.1 hz]

/-- Unmarked axial normalization has no residual source automorphisms, and
its representatives are unique on the whole closed source. -/
theorem unmarkedDisc_quotient_eq_iff_eqOn_of_axialCentrePhase
    (u v : MarkedDisc (L := L) J 0 B) (axial : M → ℂ)
    (hu : u.map.val.HasAxialCentre axial 0) (hv : v.map.val.HasAxialCentre axial 0)
    (hu₁ : u.map.val.HasAxialPhase axial 1) (hv₁ : v.map.val.HasAxialPhase axial 1) :
    (Quotient.mk _ u : DiscModuli (L := L) J 0 B) = Quotient.mk _ v ↔
      EqOn u.map.val v.map.val closedDisc := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨f, he, -⟩
    have h1 : (1 : ℂ) ∈ discBoundary := by simp
    have h1u := (hu₁ 1 h1).2 rfl
    have ha := congrArg axial (he (sphere_subset_closedBall h1))
    have h1v : (axial (v.map.val (f.toFun 1))).im = 0 ∧
        0 < (axial (v.map.val (f.toFun 1))).re :=
      ⟨(congrArg Complex.im ha).symm.trans h1u.1, (congrArg Complex.re ha) ▸ h1u.2⟩
    exact eqOn_of_centre_and_fixed_one hu hv f he
      ((hv₁ _ (f.boundary h1)).1 h1v)
  · intro he
    exact ⟨DiscAutomorphism.refl, he, fun i ↦ i.elim0⟩

end JainFirst.Floer
