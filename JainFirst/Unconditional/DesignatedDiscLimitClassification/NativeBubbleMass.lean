module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeBubbleLeaf
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BubbleLabels
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.SphereTameness
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.MassBudget
import all JainFirst.Floer.Cards.MinimalDiscCompactness
import all JainFirst.Floer.Disc
import all JainFirst.NativeInterface.V2.Boundary

/-! The exact total bubble energy is the sum of the given zero-ended
components. At the first disc cost only one native nonconstant disc can
remain, and all other zero-ended maps are constant on their real source. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

noncomputable def nativeBubbleVertices (B : ParametrizedBuilding D J) : Finset (Fin (B.val.edges+1)) := by
  classical
  exact Finset.univ.filter (fun v ↦ ((B.val.component v).ends D J).length = 0)

theorem mem_nativeBubbleVertices (B : ParametrizedBuilding D J) (v : Fin (B.val.edges+1)) :
    v ∈ nativeBubbleVertices B ↔ ((B.val.component v).ends D J).length = 0 := by
  classical
  simp [nativeBubbleVertices]

def nativeBubbleMass (B : ParametrizedBuilding D J) : ℝ :=
  ∑ v ∈ nativeBubbleVertices B,(B.val.component v).energy D J

def NativeConstantComponent (C : BuildingComponent D J) : Prop :=
  ∃ x, ∀ w ∈ C.source D J,C.map D J w = x

private theorem constant_native_disc_iff (k : O) (d : HolomorphicDisc I (L k) (J k)) :
    NativeConstantComponent (.disc k d : BuildingComponent D J) ↔ ¬d.val.Nonconstant := by
  constructor
  · rintro ⟨y,hy⟩ ⟨x,x',hxx⟩
    exact hxx ((hy (x.val : OnePoint ℂ) ⟨_,x.property,rfl⟩).trans
      (hy (x'.val : OnePoint ℂ) ⟨_,x'.property,rfl⟩).symm)
  · intro hn
    refine ⟨d.val 0,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    by_contra hne
    exact hn ⟨⟨x,hx⟩,⟨0,by simp [closedDisc]⟩,hne⟩

/-- Each actual zero-ended component contributes a real nonnegative
energy, with a sharp cost for precisely the nonconstant components.
The only geometric inputs are the static disc/sphere area periods. -/
theorem native_bubble_mass_pointwise
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1,D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u B) (hJ : ∀ a,form.Tames (J a))
    {cost : ℝ} (hCost : 0 < cost)
    (hDiscGap : ∀ k, k = X 0 ∨ k = X 1 → ∀ d : HolomorphicDisc I (L k) (J k),
      d.val.Nonconstant → cost ≤ d.val.area form)
    (hSphereGap : ∀ Q : SmoothAlmostComplexStructure I M, form.Tames Q →
      ∀ s : HolomorphicSphere Q, (∃ p q,s.val p ≠ s.val q) → cost < s.area form)
    (v : Fin (B.val.edges+1)) (hv : v ∈ nativeBubbleVertices B) :
    (NativeConstantComponent (B.val.component v) → (B.val.component v).energy D J = 0) ∧
    (¬ NativeConstantComponent (B.val.component v) → cost ≤ (B.val.component v).energy D J) ∧
    (∀ (k : O) (Q : SmoothAlmostComplexStructure I M) (s : HolomorphicSphere Q),
      B.val.component v = .sphere k Q s → (B.val.component v).energy D J ≠ cost) := by
  classical
  have hHasMain : ∃ v, 0 < ((B.val.component v).ends D J).length := by
    obtain ⟨_,_,_,_,_,_,_,⟨ext,_,he,_,_⟩,_,_,_,_⟩ := h
    exact ⟨(ext 0).1,(Nat.zero_le _).trans_lt (List.getElem?_eq_some_iff.1 (he 0)).choose⟩
  have hs := native_sphere_tame_of_connected_actual_nodes B hJ hHasMain v
  have hLen := (mem_nativeBubbleVertices B v).1 hv
  cases he : B.val.component v with
  | main n Y y o d f =>
    rw [he,BuildingComponent.ends,List.length_ofFn] at hLen
    omega
  | disc k d =>
    have hK := native_disc_bubble_label_is_literal_side h v k d he
    refine ⟨fun hn ↦ d.val.area_eq_zero_of_not_nonconstant ((constant_native_disc_iff k d).1 hn),
      fun hn ↦ hDiscGap k hK d (by exact not_not.mp (fun x ↦ hn ((constant_native_disc_iff k d).2 x))),
      ?_⟩
    intro a Q s he
    cases he
  | sphere k Q s =>
    have ht := hs k Q s he
    have hConst : NativeConstantComponent (.sphere k Q s : BuildingComponent D J) ↔
        ¬ ∃ p q,s.val p ≠ s.val q := by
      constructor
      · rintro ⟨y,hy⟩ ⟨p,q,hpq⟩
        exact hpq ((hy p (mem_univ _)).trans (hy q (mem_univ _)).symm)
      · intro hn
        exact ⟨s.val OnePoint.infty,fun p _ ↦ not_not.mp (fun hp ↦ hn ⟨p,OnePoint.infty,hp⟩)⟩
    have hZero : NativeConstantComponent (.sphere k Q s : BuildingComponent D J) → s.area form = 0 :=
      fun h ↦ sphereArea_eq_zero_of_constant s
        (fun p q ↦ not_not.mp (fun hpq ↦ hConst.1 h ⟨p,q,hpq⟩))
    have hGap : ¬ NativeConstantComponent (.sphere k Q s : BuildingComponent D J) → cost < s.area form :=
      fun h ↦ hSphereGap Q ht s (not_not.mp (fun h' ↦ h (hConst.2 h')))
    refine ⟨hZero,fun h ↦ (hGap h).le,?_⟩
    intro a Q' s' _
    by_cases hS : NativeConstantComponent (.sphere k Q s : BuildingComponent D J)
    · exact fun hv ↦ hCost.ne ((hZero hS).symm.trans hv)
    · exact (hGap hS).ne'

/-- The threshold selects the actual single nonconstant disc, and
quantifies over *every other* actual zero-ended vertex. -/
theorem native_first_bubble_mass_unique_disc
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1,D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u B)
    (hNoOne : ∀ v, ((B.val.component v).ends D J).length ≠ 1)
    (hBubble : (nativeBubbleVertices B).Nonempty)
    (hJ : ∀ a,form.Tames (J a)) {cost : ℝ} (hCost : 0 < cost)
    (hDiscGap : ∀ k, k = X 0 ∨ k = X 1 → ∀ d : HolomorphicDisc I (L k) (J k),
      d.val.Nonconstant → cost ≤ d.val.area form)
    (hSphereGap : ∀ Q : SmoothAlmostComplexStructure I M,form.Tames Q →
      ∀ s : HolomorphicSphere Q, (∃ p q,s.val p ≠ s.val q) → cost < s.area form) :
    cost ≤ nativeBubbleMass B ∧
    (nativeBubbleMass B ≤ cost →
      ∃ (vDisc : Fin (B.val.edges+1)) (k : O) (d : HolomorphicDisc I (L k) (J k)),
        B.val.component vDisc = .disc k d ∧ d.val.Nonconstant ∧ d.val.area form = cost ∧
        ∀ v, v ≠ vDisc → v ∈ nativeBubbleVertices B → NativeConstantComponent (B.val.component v)) := by
  classical
  let S := nativeBubbleVertices B
  let mass (v : Fin (B.val.edges+1)) := (B.val.component v).energy D J
  let bound (v : Fin (B.val.edges+1)) (hv : v ∈ S) :=
    native_bubble_mass_pointwise h hJ hCost hDiscGap hSphereGap v hv
  obtain ⟨w,hw₀⟩ := hBubble
  obtain ⟨v,hv,hNC⟩ := native_bubbled_limit_has_nonconstant_bubble h hNoOne
    ⟨w,(mem_nativeBubbleVertices B w).1 hw₀⟩
  have hvS : v ∈ S := (mem_nativeBubbleVertices B v).2 hv
  have hN (j : Fin (B.val.edges+1)) (hj : j ∈ S) : 0 ≤ mass j := by
    by_cases hC : NativeConstantComponent (B.val.component j)
    · change 0 ≤ (B.val.component j).energy D J
      rw [(bound j hj).1 hC]
    · exact hCost.le.trans ((bound j hj).2.1 hC)
  have hPos : 0 < mass v := hCost.trans_le ((bound v hvS).2.1 hNC)
  have hLow : cost ≤ nativeBubbleMass B :=
    ((bound v hvS).2.1 hNC).trans (Finset.single_le_sum hN hvS)
  refine ⟨hLow,fun hMax ↦ ?_⟩
  obtain ⟨j,hj,hEq,_,hZero⟩ := first_cost_saturates_native_mass mass S hN (fun r hr hp ↦
    (bound r hr).2.1 (fun hC ↦ (not_lt_of_ge (le_of_eq ((bound r hr).1 hC))) hp))
    hMax ⟨v,hvS,hPos⟩
  have hOther (v : Fin (B.val.edges+1)) (hne : v ≠ j) (hv : v ∈ S) :
      NativeConstantComponent (B.val.component v) := by
    by_contra h
    have hB := (bound v hv).2.1 h
    have hz := hZero v hv hne
    change cost ≤ mass v at hB
    rw [hz] at hB
    exact (not_le_of_gt hCost) hB
  have hLen := (mem_nativeBubbleVertices B j).1 hj
  have hNotSphere := (bound j hj).2.2
  cases he : B.val.component j with
  | main n Y y o dom f =>
    rw [he,BuildingComponent.ends,List.length_ofFn] at hLen
    omega
  | disc k d =>
    have hA : d.val.area form = cost := by simpa only [mass,he,BuildingComponent.energy] using hEq
    have hn' : d.val.Nonconstant := by
      by_contra h
      exact hCost.ne' (hA.symm.trans (d.val.area_eq_zero_of_not_nonconstant h))
    exact ⟨j,k,d,he,hn',hA,hOther⟩
  | sphere k Q s => exact (hNotSphere k Q s he hEq).elim

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_first_bubble_mass_unique_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_first_bubble_mass_unique_disc
