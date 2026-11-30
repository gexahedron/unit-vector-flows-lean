module

public import JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
The cuts are open on the punctured original component in each fixed fibre.
The overlap change of coordinates is the composition of the actual gauges.
-/

open Complex Function Metric Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid}

/-- Relative openness on every original punctured component, with the
gluing parameter fixed. -/
def AffineCutFamily.OpenRegions {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep}
    (C : AffineCutFamily A) : Prop :=
  ∀ v, IsOpen {z : (T.domain v).surface | z.val ∈ C.region v}

private theorem affineRadius_continuous {n m : ℕ} (d : Domain n) (e : Domain m) (a : Fin n) (r : ℝ)
    (f : DiscAutomorphism) (hOut : f.toFun (e.puncture 0) = 1) :
    Continuous (fun z : e.surface ↦ ‖rootOffset d a r (f.toFun z.val)‖) := by
  have hf : Continuous (fun z : e.surface ↦ f.toFun z.val) :=
    continuousOn_iff_continuous_domRestrict.mp (f.continuous.mono fun _ hz ↦ hz.1)
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  have hne : f.toFun z.val ≠ 1 := by
    intro hz
    have h₀ : e.puncture 0 ∈ closedDisc := sphere_subset_closedBall (e.puncture_mem_discBoundary 0)
    exact z.property.2 ⟨0, f.inverse.1.injOn h₀ z.property.1 (hOut.trans hz.symm)⟩
  have hInv := (contDiffAt_inverseCayley hne).continuousAt.comp (x := z) hf.continuousAt
  exact (hInv.sub continuousAt_const).norm

private theorem open_parentCut {n : ℕ} (d : Domain n) (a : Fin n) (r : ℝ) :
    IsOpen {z : d.surface | z.val ∈ parentCut d a r} := by
  have h : {z : d.surface | z.val ∈ parentCut d a r} =
      {z : d.surface | innerRadius d a r < ‖rootOffset d a r ((outputFrame d).toFun z.val)‖} := by
    ext z
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨z.property, hz⟩⟩
  rw [h]
  exact isOpen_lt continuous_const (affineRadius_continuous d d a r (outputFrame d) (outputFrame_output d))

private theorem open_childCut {n m : ℕ} (d : Domain n) (e : Domain m) (a : Fin n) (hc : 1 ≤ m)
    (r : ℝ) (hr : 0 < r) : IsOpen {z : e.surface | z.val ∈ childCut d e a hc r hr} := by
  have h : {z : e.surface | z.val ∈ childCut d e a hc r hr} =
      {z : e.surface | ‖rootOffset d a r ((childGauge d e a hc r hr).toFun z.val)‖ < outerRadius d a r} := by
    ext z
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨z.property, hz⟩⟩
  rw [h]
  exact isOpen_lt (affineRadius_continuous d e a r (childGauge d e a hc r hr) (childGauge_output d e a hc r hr))
    continuous_const

theorem singleAffineCutFamily_openRegions (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) : (T.singleAffineCutFamily hT a r hr hr').OpenRegions := by
  intro v
  change IsOpen {z : (T.domain v).surface | z.val ∈ singleCutRegion T hT a r hr v}
  by_cases hV : v = a.succ
  · subst v
    rw [singleCutRegion, ite_eq_left rfl]
    exact open_childCut _ _ _ _ _ _
  · rw [singleCutRegion, ite_eq_right hV]
    by_cases hP : v = T.parent a
    · subst v
      rw [ite_eq_left rfl]
      exact open_parentCut _ _ _
    · rw [ite_eq_right hP]
      have h : {z : (T.domain v).surface | z.val ∈ (T.domain v).surface} = univ :=
        eq_univ_iff_forall.mpr fun z ↦ z.property
      rw [h]
      exact isOpen_univ

theorem AffineCutFamily.trans_openRegions {step keep : Set (Fin T.edges)}
    {A : AffineContraction T hT step} (hsub : keep ⊆ step)
    {B : AffineContraction A.contraction.tree A.contraction.valid (A.contraction.pullbackKeep keep)}
    (C : AffineCutFamily A) (D : AffineCutFamily B) (hC : C.OpenRegions) (hD : D.OpenRegions) :
    (C.trans hsub D).OpenRegions := by
  intro v
  let w := A.contraction.vertex v
  let W := (A.contraction.tree.domain w).surface
  let V := (T.domain v).surface
  let f := (A.gauge v).toFun
  have hd : IsOpen {z : W | z.val ∈ D.region w} := hD w
  obtain ⟨U, hU, hEq⟩ := isOpen_induced_iff.mp hd
  have hk : ∀ z : W, z.val ∈ U ↔ z.val ∈ D.region w := by
    intro z
    exact Set.ext_iff.mp hEq z
  let F (z : V) := f z.val
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp
    ((A.gauge v).continuous.mono fun _ hz ↦ hz.1)
  have h : {z : V | z.val ∈ (C.trans hsub D).region v} =
      {z : V | z.val ∈ C.region v} ∩ F ⁻¹' U := by
    ext z
    change (z.val ∈ C.region v ∧ f z.val ∈ D.region w) ↔ (z.val ∈ C.region v ∧ f z.val ∈ U)
    exact and_congr_right fun hz ↦ (hk ⟨f z.val, C.mapsTo v hz⟩).symm
  rw [h]
  exact (hC v).inter (hU.preimage hF)

private theorem identityCutFamily_openRegions (T : DomainTree O) (hT : T.Valid)
    (keep : Set (Fin T.edges)) (hall : ∀ e, e ∈ keep) : (identityCutFamily T hT keep hall).OpenRegions := by
  intro v
  have h : {z : (T.domain v).surface | z.val ∈ (identityCutFamily T hT keep hall).region v} = univ :=
    eq_univ_iff_forall.mpr fun z ↦ z.property
  rw [h]
  exact isOpen_univ

private theorem affineBoundedCuts_openRegions (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) :
    (affineBoundedCuts fuel T hT p hp hF).OpenRegions := by
  induction fuel generalizing T with
  | zero =>
    rw [affineBoundedCuts]
    exact identityCutFamily_openRegions T hT _ _
  | succ fuel ih =>
    classical
    intro v
    by_cases hall : ∀ e, p e = 0
    · let A := affineIdentity T hT {e | p e = 0} hall
      let D := identityCutFamily T hT {e | p e = 0} hall
      have hA : affineBounded (fuel + 1) T hT p hp hF = A := by
        simp only [affineBounded, dite_eq_left hall, A]
      have hD : HEq (affineBoundedCuts (fuel + 1) T hT p hp hF) D := by
        simp only [affineBoundedCuts, dite_eq_left hall, D]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      rw [region_eq_of_heq hA hD v]
      exact identityCutFamily_openRegions T hT _ hall v
    · let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
      have hn : sewn.Nonempty := by
        obtain ⟨e, he⟩ := not_forall.mp hall
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      let a := sewn.max' hn
      have ha : p a ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem sewn hn)).2
      let r := oneNodeScale (p a)
      have hr : 0 < r := oneNodeScale_pos (lt_of_le_of_ne (hp a) ha.symm)
      have hr' : r < 1 / 4 := oneNodeScale_lt _
      let A := singleAt T hT a r hr hr'
      have hsub : {e | p e = 0} ⊆ {e | e ≠ a} := fun e he hEq ↦ ha (hEq ▸ he)
      let q (e : Fin A.contraction.tree.edges) := p (A.contraction.retained e).val
      have hq (e : Fin A.contraction.tree.edges) : 0 ≤ q e := hp _
      have hFuel : A.contraction.tree.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      let B := affineBounded fuel A.contraction.tree A.contraction.valid q hq hFuel
      let C := singleAffineCutFamily T hT a r hr hr'
      let D := affineBoundedCuts fuel A.contraction.tree A.contraction.valid q hq hFuel
      have hA : affineBounded (fuel + 1) T hT p hp hF = A.trans hsub B := by
        rw [affineBounded, dite_eq_right hall]
      have hCD : HEq (affineBoundedCuts (fuel + 1) T hT p hp hF) (C.trans hsub D) := by
        simp only [affineBoundedCuts, dite_eq_right hall]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      rw [region_eq_of_heq hA hCD v]
      have hc : C.OpenRegions := singleAffineCutFamily_openRegions T hT a r hr hr'
      have hd : D.OpenRegions := ih A.contraction.tree A.contraction.valid q hq hFuel
      exact C.trans_openRegions hsub D hc hd v

theorem affineCutFamily_openRegions (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) : (T.affineCutFamily hT p hp).OpenRegions :=
  affineBoundedCuts_openRegions T.edges T hT p.1 hp le_rfl

theorem affineSewingPatch_openSlice (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (v : Fin (T.edges + 1)) :
    IsOpen {z : (T.domain v).surface | (p, z.val) ∈ (T.affineSewingPatch hT b v).region} := by
  by_cases hp : ∀ e, 0 ≤ p.1 e
  · have h := affineCutFamily_openRegions T hT p hp v
    have heq : {z : (T.domain v).surface | (p, z.val) ∈ (T.affineSewingPatch hT b v).region} =
        {z : (T.domain v).surface | z.val ∈ (T.affineCutFamily hT p hp).region v} := by
      ext z
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hp, hz⟩⟩
    rwa [heq]
  · have heq : {z : (T.domain v).surface | (p, z.val) ∈ (T.affineSewingPatch hT b v).region} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨hp', _⟩
      exact hp hp'
    rw [heq]
    exact isOpen_empty

/-- On a fixed fibre, a transition lands in the next actual cut exactly
when the original image lies in that patch's image. -/
theorem affineSewingPatch_transition (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (v w : Fin (T.edges + 1)) {z : ℂ} (hz : (p, z) ∈ (T.affineSewingPatch hT b v).region) :
    let A := T.affineContract hT p hp
    let f := (A.gauge v).trans (A.gauge w).symm
    (p, f.toFun z) ∈ (T.affineSewingPatch hT b w).region ↔
      (T.affineSewingPatch hT b v).embed p z ∈ T.affineSewingPatchImage hT w p := by
  let A := T.affineContract hT p hp
  let C := T.affineCutFamily hT p hp
  have hzS := T.affineSewingPatch_region_subset_surface hT v p hz
  let y := (A.gauge v).toFun z
  have hy := (A.gauge v).mapsTo_closed hzS.1
  dsimp only
  rw [affineSewingPatch_embed_eq T hT v p hp, affineSewingPatchImage_eq T hT w p hp]
  change (∃ h : ∀ e, 0 ≤ p.1 e, (A.gauge w).invFun y ∈ (T.affineCutFamily hT p h).region w) ↔ y ∈ C.image w
  constructor
  · rintro ⟨_, h⟩
    exact ⟨(A.gauge w).invFun y, h, (A.gauge w).inverse.2 hy⟩
  · rintro ⟨s, hs, he⟩
    refine ⟨hp, ?_⟩
    rw [← he, (A.gauge w).inverse.1 (C.region_subset_surface w hs).1]
    exact hs

end JainFirst.NativeInterface.V2.DomainTree
