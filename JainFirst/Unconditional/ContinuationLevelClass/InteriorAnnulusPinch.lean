module

public import JainFirst.Floer.SignedSquareHomotopy
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Piecewise

/-!
# Pinch a genuinely chart-confined interior annulus

Keep the complete original inner and outer pieces, changing only the
annulus already localized by the small-native-energy argument. On its
chosen middle circle the new map is literally the attaching value.
At the level of signed squares the original class is unchanged, since
the genuine homotopy fixes both full chords and both labelled sides.
-/

@[expose] public noncomputable section

open Function Set Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option maxHeartbeats 2600000

private def seamWeight (a c b r : ℝ) : ℝ :=
  min (max 0 (min 1 ((r-a)/(c-a)))) (max 0 (min 1 ((b-r)/(b-c))))

private theorem continuous_seamWeight (a c b : ℝ) : Continuous (seamWeight a c b) := by
  unfold seamWeight
  fun_prop

private theorem seamWeight_nonneg (a c b r : ℝ) : 0 ≤ seamWeight a c b r :=
  le_min (le_max_left _ _) (le_max_left _ _)

private theorem seamWeight_le_one (a c b r : ℝ) : seamWeight a c b r ≤ 1 :=
  (min_le_left _ _).trans (max_le zero_le_one (min_le_left _ _))

private theorem seamWeight_zero {a c b r : ℝ} (hac : a < c) (hcb : c < b)
    (hr : r ≤ a ∨ b ≤ r) : seamWeight a c b r = 0 := by
  rcases hr with hr | hr
  · have hq : (r-a)/(c-a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr hac.le)
    unfold seamWeight
    rw [max_eq_left ((min_le_right _ _).trans hq), min_eq_left (le_max_left _ _)]
  · have hq : (b-r)/(b-c) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr hcb.le)
    unfold seamWeight
    rw [max_eq_left ((min_le_right _ _).trans hq), min_eq_right (le_max_left _ _)]

private theorem seamWeight_mid {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    seamWeight a c b c = 1 := by
  simp [seamWeight, sub_ne_zero.mpr hac.ne', sub_ne_zero.mpr hcb.ne']

theorem exists_interior_annulus_pinch
    {X M V : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : C(X,M)) (r : C(X,ℝ)) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (ψ : OpenPartialHomeomorph M V) {K : Set V} (hK : Convex ℝ K)
    (hKW : K ⊆ ψ.target) {p : M} (hp : p ∈ ψ.source) (hpK : ψ p ∈ K)
    (hf : MapsTo f (r ⁻¹' Icc a b) ψ.source)
    (hChart : MapsTo (ψ ∘ f) (r ⁻¹' Icc a b) K) :
    ∃ g : C(X,M), ∃ H : f.Homotopy g,
      (∀ t x, r x ≤ a ∨ b ≤ r x → H (t,x) = f x) ∧
      (∀ x, r x = c → g x = p) ∧
      ∀ t x, r x ∈ Icc a b → H (t,x) ∈ ψ.symm '' K := by
  classical
  let S : Set (unitInterval × X) := {q | r q.2 ∈ Ioo a b}
  let T : Set (unitInterval × X) := {q | r q.2 ∈ Icc a b}
  have ht : IsClosed T := isClosed_Icc.preimage (r.continuous.comp continuous_snd)
  have hs : IsOpen S := isOpen_Ioo.preimage (r.continuous.comp continuous_snd)
  have hST : S ⊆ T := fun _ h ↦ Ioo_subset_Icc_self h
  have hcST : closure S ⊆ T := closure_minimal hST ht
  let weight (q : unitInterval × X) : ℝ := (q.1:ℝ)*seamWeight a c b (r q.2)
  have hWgt : Continuous weight := continuous_subtype_val.comp continuous_fst |>.mul
    ((continuous_seamWeight a c b).comp (r.continuous.comp continuous_snd))
  have hWgt₀ (q : unitInterval × X) : 0 ≤ weight q :=
    mul_nonneg q.1.property.1 (seamWeight_nonneg a c b (r q.2))
  have hWgt₁ (q : unitInterval × X) : weight q ≤ 1 := calc
    _ ≤ (q.1:ℝ)*1 := mul_le_mul_of_nonneg_left (seamWeight_le_one a c b (r q.2))
      q.1.property.1
    _ ≤ 1 := by simpa only [mul_one] using q.1.property.2
  let F (q : unitInterval × X) :=
    (1-weight q) • ψ (f q.2) + weight q • ψ p
  have hF : ContinuousOn F T := by
    have h0 : ContinuousOn (fun q : unitInterval × X ↦ ψ (f q.2)) T :=
      ψ.continuousOn.comp (f.continuous.comp continuous_snd).continuousOn
        (fun _ h ↦ hf h)
    exact (((continuous_const.sub hWgt).continuousOn).smul h0).add
      (hWgt.continuousOn.smul continuousOn_const)
  have hFK (q : unitInterval × X) (hq : q ∈ T) : F q ∈ K :=
    hK (hChart hq) hpK (sub_nonneg.mpr (hWgt₁ q)) (hWgt₀ q) (sub_add_cancel _ _)
  let G₀ (q : unitInterval × X) := ψ.symm (F q)
  let G₁ (q : unitInterval × X) := f q.2
  have hG₀ : ContinuousOn G₀ T :=
    ψ.symm.continuousOn.comp hF fun q hq ↦ hKW (hFK q hq)
  have hG₁ : Continuous G₁ := f.continuous.comp continuous_snd
  have hOutside (q : unitInterval × X) (hq : q ∉ S) : r q.2 ≤ a ∨ b ≤ r q.2 := by
    change ¬ (a < r q.2 ∧ r q.2 < b) at hq
    simpa only [not_and_or, not_lt] using hq
  have hGlue (q : unitInterval × X) (hqT : q ∈ T) (hqS : q ∉ S) : G₀ q = G₁ q := by
    have hW := seamWeight_zero hac hcb (hOutside q hqS)
    change ψ.symm ((1-(q.1:ℝ)*seamWeight a c b (r q.2)) • ψ (f q.2) +
      ((q.1:ℝ)*seamWeight a c b (r q.2)) • ψ p) = f q.2
    simpa only [hW, mul_zero, sub_zero, one_smul, zero_smul, add_zero] using
      ψ.left_inv (hf hqT)
  let G : C(unitInterval × X,M) :=
    ⟨S.piecewise G₀ G₁,
      continuous_piecewise (fun q hq ↦ hGlue q (hcST hq.1)
        (by simpa only [hs.interior_eq] using hq.2))
        (hG₀.mono hcST) hG₁.continuousOn⟩
  let g : C(X,M) := G.comp ⟨fun x ↦ (1,x), continuous_const.prodMk continuous_id⟩
  let H : f.Homotopy g :=
    { toFun := G
      continuous_toFun := G.continuous
      map_zero_left := by
        intro x
        change S.piecewise G₀ G₁ (0,x) = f x
        by_cases h : ((0 : unitInterval),x) ∈ S
        · rw [piecewise_eq_of_mem S _ _ h]
          change ψ.symm ((1-(0:ℝ)*seamWeight a c b (r x)) • ψ (f x) +
            ((0:ℝ)*seamWeight a c b (r x)) • ψ p) = f x
          simpa only [zero_mul, sub_zero, one_smul, zero_smul, add_zero] using
            ψ.left_inv (hf (hST h))
        · exact piecewise_eq_of_notMem S _ _ h
      map_one_left := fun _ ↦ rfl }
  refine ⟨g,H,?_,?_,?_⟩
  · intro t x hx
    change S.piecewise G₀ G₁ (t,x) = f x
    apply piecewise_eq_of_notMem
    rintro ⟨hx₁,hx₂⟩
    exact hx.elim (fun h ↦ h.not_gt hx₁) (fun h ↦ h.not_gt hx₂)
  · intro x hx
    change S.piecewise G₀ G₁ (1,x) = p
    have h : ((1 : unitInterval),x) ∈ S := by
      change r x ∈ Ioo a b
      rw [hx]
      exact ⟨hac,hcb⟩
    rw [piecewise_eq_of_mem S _ _ h]
    change ψ.symm ((1-(1:ℝ)*seamWeight a c b (r x)) • ψ (f x) +
      ((1:ℝ)*seamWeight a c b (r x)) • ψ p) = p
    simpa only [hx,seamWeight_mid hac hcb,mul_one,sub_self,zero_smul,one_smul,zero_add] using
      ψ.left_inv hp
  · intro t x hx
    have hxT : (t,x) ∈ T := hx
    change S.piecewise G₀ G₁ (t,x) ∈ ψ.symm '' K
    by_cases hxS : (t,x) ∈ S
    · rw [piecewise_eq_of_mem S _ _ hxS]
      exact ⟨F (t,x),hFK (t,x) hxT,rfl⟩
    · rw [piecewise_eq_of_notMem S _ _ hxS,← hGlue (t,x) hxT hxS]
      exact ⟨F (t,x),hFK (t,x) hxT,rfl⟩

section SignedSquare
open Floer
local notation "Sq" => ChordInterval × ChordInterval

/-- A supported literal circular pinch is available on the actual labelled
square. It preserves both whole chords and its exact integral class. -/
theorem signedSquare_exists_interior_annulus_pinch
    {M V O : Type} [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : O → Set M) (lo hi : O) (f : C(Sq,M))
    (hf₀ : ∀ s, f (s,0) ∈ L lo) (hf₁ : ∀ s, f (s,1) ∈ L hi)
    (r : C(Sq,ℝ)) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (h₀ : ∀ s, r (s,0) ≤ a ∨ b ≤ r (s,0)) (h₁ : ∀ s, r (s,1) ≤ a ∨ b ≤ r (s,1))
    (hL : ∀ t, r (0,t) ≤ a ∨ b ≤ r (0,t)) (hR : ∀ t, r (1,t) ≤ a ∨ b ≤ r (1,t))
    (ψ : OpenPartialHomeomorph M V) {K : Set V} (hK : Convex ℝ K)
    (hKW : K ⊆ ψ.target) {p : M} (hp : p ∈ ψ.source) (hpK : ψ p ∈ K)
    (hf : MapsTo f (r ⁻¹' Icc a b) ψ.source)
    (hChart : MapsTo (ψ ∘ f) (r ⁻¹' Icc a b) K) :
    ∃ g : C(Sq,M), ∃ hg₀ : ∀ s, g (s,0) ∈ L lo, ∃ hg₁ : ∀ s, g (s,1) ∈ L hi,
      signedSquareClass L lo hi f hf₀ hf₁ = signedSquareClass L lo hi g hg₀ hg₁ ∧
      (∀ x, r x ≤ a ∨ b ≤ r x → g x = f x) ∧ (∀ x, r x = c → g x = p) := by
  obtain ⟨g,H,hFix,hSeam,-⟩ := exists_interior_annulus_pinch f r hac hcb ψ hK hKW hp hpK hf hChart
  have hG (x : Sq) (hx : r x ≤ a ∨ b ≤ r x) : g x = f x :=
    (H.apply_one x).symm.trans (hFix 1 x hx)
  have hg₀ (s : ChordInterval) : g (s,0) ∈ L lo := hG (s,0) (h₀ s) ▸ hf₀ s
  have hg₁ (s : ChordInterval) : g (s,1) ∈ L hi := hG (s,1) (h₁ s) ▸ hf₁ s
  refine ⟨g,hg₀,hg₁,?_,hG,hSeam⟩
  exact signedSquareClass_eq_of_fixed_end_homotopy L lo hi f g hf₀ hf₁ hg₀ hg₁ H
    (signedSquareEnd f 0) (signedSquareEnd f 1)
    (fun t s ↦ hFix t (s,0) (h₀ s) ▸ hf₀ s)
    (fun t s ↦ hFix t (s,1) (h₁ s) ▸ hf₁ s)
    (fun t x ↦ hFix t (0,x) (hL x))
    (fun t x ↦ hFix t (1,x) (hR x))

end SignedSquare
end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_interior_annulus_pinch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_interior_annulus_pinch

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.signedSquare_exists_interior_annulus_pinch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signedSquare_exists_interior_annulus_pinch
