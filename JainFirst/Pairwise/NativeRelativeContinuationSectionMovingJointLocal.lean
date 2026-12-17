module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph

/-!
# Restriction of the joint zero homeomorphism

The local section is fixed before the coefficient formula is recovered.
The value factorization need only hold on its open chart domain.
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
/-- The factorization only needs to describe the given local section. -/
theorem exists_joint_nativeZero_homeomorph_of_local_factorization
    (L : X →L[ℝ] Y) (V : X →L[ℝ] Z)
    (hClosed : IsClosed (L.range : Set Y))
    (hFinite : FiniteDimensional ℝ L.ker) (hV : InjOn V (L.ker : Set X))
    (Ψ : X × P → Y) (B : Z × P → X →L[ℝ] Y) (F : Z × P → Y)
    (p₀ : P) (U : Set (Z × P)) (hU : IsOpen U) (h0U : (0,p₀) ∈ U)
    (hB : ContinuousOn B U) (hF : ContinuousOn F U) (hBL : B (0,p₀) = L)
    (region : Set X) (hRegion : IsOpen region) (h0Region : (0 : X) ∈ region)
    (Q : Set P) (hQ : IsOpen Q) (h0Q : p₀ ∈ Q)
    (hFactor : ∀ x ∈ region ×ˢ Q, Ψ x = B (V x.1,x.2) x.1 + F (V x.1,x.2))
    (physicalMap : P → X → M) (m₀ : M) (hMap0 : physicalMap p₀ 0 = m₀)
    (hPhysical : ContinuousOn (fun x : X × P ↦ (x.2,physicalMap x.2 x.1))
      (region ×ˢ Q))
    (native : P × M → Prop)
    (hNative : ∀ x ∈ region, ∀ p ∈ Q, Ψ (x,p) = 0 → native (p,physicalMap p x))
    (hRecover : ∀ r > (0 : ℝ), ∃ O : Set (P × M),
      IsOpen O ∧ (p₀,m₀) ∈ O ∧ ∀ y ∈ O, native y → y.1 ∈ Q →
        ∃ x ∈ region, ‖V x‖ < r ∧ (y.1,physicalMap y.1 x) = y ∧ Ψ (x,y.1) = 0)
    (hRead : ∃ (r : ℝ) (O : Set (P × M)), 0 < r ∧ IsOpen O ∧ (p₀,m₀) ∈ O ∧
      ∃ read : O → Z, Continuous read ∧
        ∀ p x, x ∈ region → ‖V x‖ < r → ∀ hx : (p,physicalMap p x) ∈ O,
          read ⟨(p,physicalMap p x),hx⟩ = V x) :
    ∃ (N : Set (X × P)) (O : Set (P × M)),
      IsOpen N ∧ (0,p₀) ∈ N ∧ N ⊆ region ×ˢ Q ∧ IsOpen O ∧ (p₀,m₀) ∈ O ∧
      ∃ e : {x : X × P // x ∈ N ∧ Ψ x = 0} ≃ₜ
        {y : P × M // y ∈ O ∧ native y},
        ∀ x, (e x).val = (x.val.2,physicalMap x.val.2 x.val.1) := by
  let Φ (x : X × P) := B (V x.1,x.2) x.1 + F (V x.1,x.2)
  have hNΦ : ∀ x ∈ region, ∀ p ∈ Q, Φ (x,p) = 0 → native (p,physicalMap p x) := by
    intro x hx p hp h
    exact hNative x hx p hp ((hFactor _ ⟨hx,hp⟩).trans h)
  have hRΦ : ∀ r > (0 : ℝ), ∃ O : Set (P × M),
      IsOpen O ∧ (p₀,m₀) ∈ O ∧ ∀ y ∈ O, native y →
        ∃ x ∈ region, ‖V x‖ < r ∧ (y.1,physicalMap y.1 x) = y ∧ Φ (x,y.1) = 0 := by
    intro r hr
    obtain ⟨O,hO,ho,h⟩ := hRecover r hr
    refine ⟨O ∩ (Q ×ˢ univ),hO.inter (hQ.prod isOpen_univ),⟨ho,h0Q,mem_univ _⟩,?_⟩
    intro y hy hn
    obtain ⟨x,hx,hv,he,hz⟩ := h y hy.1 hn hy.2.1
    exact ⟨x,hx,hv,he,(hFactor _ ⟨hx,hy.2.1⟩).symm.trans hz⟩
  obtain ⟨N,O,hN,h0,hSub,hO,ho,e,he⟩ :=
    exists_joint_nativeZero_homeomorph_of_value_factorization L V hClosed hFinite hV
      Φ B F (fun _ ↦ rfl) p₀ U hU h0U hB hF hBL region hRegion h0Region Q hQ h0Q
      physicalMap m₀ hMap0 hPhysical native hNΦ hRΦ hRead
  have hS : {x : X × P | x ∈ N ∧ Ψ x = 0} = {x | x ∈ N ∧ Φ x = 0} := by
    ext x
    exact and_congr_right (fun hx ↦ congrArg (· = 0) (hFactor x (hSub hx)) |>.to_iff)
  exact ⟨N,O,hN,h0,hSub,hO,ho,(Homeomorph.setCongr hS).trans e,
    fun x ↦ he ((Homeomorph.setCongr hS) x)⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving
