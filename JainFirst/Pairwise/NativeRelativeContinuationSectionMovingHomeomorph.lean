module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeTopology

/-!
# Research draft: local topology for joint native zeros

This source is uncompiled and outside the active contribution manifest.
The input is the closed range and finite kernel of the exact fixed-state
operator in the displayed value factorization. The parameter and physical
map vary jointly. No onto derivative, new completion or weighted-coordinate
nearness of the native candidate is assumed.
-/

@[expose] public noncomputable section

open Function Metric Set Topology
open scoped Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {X Y Z P M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace M]

omit [NormedSpace ℝ P] in
/-- Joint physical charts are homeomorphisms on the actual local zeros when
one continuous observed-value readout separates the kernel of the same
closed-range state operator. Both neighbourhoods are open in their original
ambient topologies; the native neighbourhood precedes each candidate. -/
theorem exists_joint_nativeZero_homeomorph_of_value_factorization
    (L : X →L[ℝ] Y) (V : X →L[ℝ] Z)
    (hClosed : IsClosed (L.range : Set Y))
    (hFinite : FiniteDimensional ℝ L.ker) (hV : InjOn V (L.ker : Set X))
    (Ψ : X × P → Y) (B : Z × P → X →L[ℝ] Y) (F : Z × P → Y)
    (hFactor : ∀ x : X × P, Ψ x = B (V x.1,x.2) x.1 + F (V x.1,x.2))
    (p₀ : P) (U : Set (Z × P)) (hU : IsOpen U) (h0U : (0,p₀) ∈ U)
    (hB : ContinuousOn B U) (hF : ContinuousOn F U) (hBL : B (0,p₀) = L)
    (region : Set X) (hRegion : IsOpen region) (h0Region : (0 : X) ∈ region)
    (Q : Set P) (hQ : IsOpen Q) (h0Q : p₀ ∈ Q)
    (physicalMap : P → X → M) (m₀ : M) (hMap0 : physicalMap p₀ 0 = m₀)
    (hPhysical : ContinuousOn (fun x : X × P ↦ (x.2,physicalMap x.2 x.1))
      (region ×ˢ Q))
    (native : P × M → Prop)
    (hNative : ∀ x ∈ region, ∀ p ∈ Q, Ψ (x,p) = 0 → native (p,physicalMap p x))
    (hRecover : ∀ r > (0 : ℝ), ∃ O : Set (P × M),
      IsOpen O ∧ (p₀,m₀) ∈ O ∧ ∀ y ∈ O, native y →
        ∃ x ∈ region, ‖V x‖ < r ∧ (y.1,physicalMap y.1 x) = y ∧ Ψ (x,y.1) = 0)
    (hRead : ∃ (r : ℝ) (O : Set (P × M)), 0 < r ∧ IsOpen O ∧ (p₀,m₀) ∈ O ∧
      ∃ read : O → Z, Continuous read ∧
        ∀ p x, x ∈ region → ‖V x‖ < r → ∀ hx : (p,physicalMap p x) ∈ O,
          read ⟨(p,physicalMap p x),hx⟩ = V x) :
    ∃ (N : Set (X × P)) (O : Set (P × M)),
      IsOpen N ∧ (0,p₀) ∈ N ∧ IsOpen O ∧ (p₀,m₀) ∈ O ∧
      ∃ e : {x : X × P // x ∈ N ∧ Ψ x = 0} ≃ₜ
        {y : P × M // y ∈ O ∧ native y},
        ∀ x, (e x).val = (x.val.2,physicalMap x.val.2 x.val.1) := by
  obtain ⟨rr, hrr, _, hEmbedding⟩ :=
    exists_isEmbedding_value_parameter_on_relative_zeros L V hClosed hFinite hV
      B F U hU h0U hB hF hBL
  obtain ⟨r₀,O₀,hr₀,hO₀,hCenter₀,read,hCont,hReadEq⟩ := hRead
  let r := min r₀ rr
  have hr : 0 < r := lt_min hr₀ hrr
  obtain ⟨O₁,hO₁,hCenter₁,hCoverage⟩ := hRecover r hr
  let O : Set (P × M) := (ball p₀ r ×ˢ univ) ∩ ((Q ×ˢ univ) ∩ (O₀ ∩ O₁))
  have hO : IsOpen O := (isOpen_ball.prod isOpen_univ).inter
    ((hQ.prod isOpen_univ).inter (hO₀.inter hO₁))
  have hp₀ : (p₀,m₀) ∈ O :=
    ⟨⟨mem_ball_self hr,mem_univ _⟩,⟨⟨h0Q,mem_univ _⟩,hCenter₀,hCenter₁⟩⟩
  let physical (x : X × P) : P × M := (x.2,physicalMap x.2 x.1)
  let observed (x : X × P) : Z × P := (V x.1,x.2)
  have hObserved : Continuous observed :=
    (V.continuous.comp continuous_fst).prodMk continuous_snd
  let N : Set (X × P) := ((region ×ˢ Q) ∩ physical ⁻¹' O) ∩
    observed ⁻¹' ball (0,p₀) r
  have hN : IsOpen N :=
    (hPhysical.isOpen_inter_preimage (hRegion.prod hQ) hO).inter
      (isOpen_ball.preimage hObserved)
  have hAt : (0,p₀) ∈ N := by
    refine ⟨⟨⟨h0Region,h0Q⟩,?_⟩,?_⟩
    · change (p₀,physicalMap p₀ 0) ∈ O
      rw [hMap0]
      exact hp₀
    · change (V (0 : X),p₀) ∈ ball (0,p₀) r
      rw [_root_.map_zero]
      exact mem_ball_self hr
  refine ⟨N,O,hN,hAt,hO,hp₀,?_⟩
  let State := {x : X × P // x ∈ N ∧ Ψ x = 0}
  let Native := {y : P × M // y ∈ O ∧ native y}
  have hIn : {x : X × P | x ∈ N ∧ Ψ x = 0} ⊆
      {x | observed x ∈ ball (0,p₀) rr ∧
        B (observed x) x.1 + F (observed x) = 0} := by
    intro x hx
    exact ⟨ball_subset_ball (min_le_right _ _) hx.1.2,(hFactor x).symm.trans hx.2⟩
  let f (x : State) : Native :=
    ⟨physical x.val,x.property.1.1.2,
      hNative x.val.1 x.property.1.1.1.1 x.val.2 x.property.1.1.1.2 x.property.2⟩
  have hf : Continuous f :=
    (hPhysical.comp_continuous continuous_subtype_val
      (fun x : State ↦ x.property.1.1.1)).subtype_mk _
  let readN (y : Native) : Z × P :=
    (read ⟨y.val,y.property.1.2.2.1⟩,y.val.1)
  have hReadN : Continuous readN :=
    (hCont.comp (continuous_subtype_val.subtype_mk _)).prodMk
      (continuous_fst.comp continuous_subtype_val)
  have hEq : readN ∘ f = fun x : State ↦ observed x.val := by
    funext x
    have hrx : ‖V x.val.1‖ < r₀ := by
      have hh := mem_ball.mp x.property.1.2
      change dist (V x.val.1,x.val.2) (0,p₀) < r at hh
      rw [Prod.dist_eq, dist_zero_right, max_lt_iff] at hh
      exact hh.1.trans_le (min_le_left _ _)
    exact Prod.ext (hReadEq x.val.2 x.val.1 x.property.1.1.1.1 hrx
      x.property.1.1.2.2.2.1) rfl
  have hComp : IsEmbedding (readN ∘ f) := hEq.symm ▸
    hEmbedding.comp (IsEmbedding.inclusion hIn)
  have hEmb : IsEmbedding f := IsEmbedding.of_comp hf hReadN hComp
  have hSurj : Surjective f := by
    intro y
    obtain ⟨x,hx,hxr,hxm,hxz⟩ := hCoverage y.val y.property.1.2.2.2 y.property.2
    have hp : physical (x,y.val.1) ∈ O := by
      change (y.val.1,physicalMap y.val.1 x) ∈ O
      rw [hxm]
      exact y.property.1
    have hObs : observed (x,y.val.1) ∈ ball (0,p₀) r := by
      apply mem_ball.mpr
      change dist (V x,y.val.1) (0,p₀) < r
      rw [Prod.dist_eq, dist_zero_right, max_lt_iff]
      exact ⟨hxr,y.property.1.1.1⟩
    refine ⟨⟨(x,y.val.1),⟨⟨⟨hx,y.property.1.2.1.1⟩,hp⟩,hObs⟩,hxz⟩,?_⟩
    exact Subtype.ext hxm
  refine ⟨hEmb.toHomeomorphOfSurjective hSurj,?_⟩
  intro x
  rw [IsEmbedding.toHomeomorphOfSurjective_apply]

end JainFirst.Pairwise.NativeRelativeContinuationMoving
