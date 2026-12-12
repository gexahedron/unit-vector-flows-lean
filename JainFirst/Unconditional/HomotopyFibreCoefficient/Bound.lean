module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Match

/-!
# Uniform estimate in the retained physical formulas

The radius is chosen once from the original tube radius and the collar
width. It does not depend on either source coordinate, the reference neck
or the chosen jet from the compact set.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

open JainFirst.Pairwise JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
  NativeRelativeContinuationSection NativeRelativeContinuationSection.Coefficients
  NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))
local notation "Par(" C ")" => (ℝ × ℝ × (ℝ × C))
local notation "Pos(" F "," C ")" => (ℝ × ℝ × C × Jet(F))

variable {F E A C : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]

variable (q : Par(C) × (F × E) → A) (clock : F → Point)
  (J : ((ℝ × C) × Point) × A → A →L[ℝ] A)
  (XH : ((ℝ × C) × Point) × A → A)

local notation "Args" => (Pos(F,C) × (E × ℝ))

/-- The actual matrix in the joint smooth tube formula. -/
def jetMatrix (T s : ℝ) (c : C) (k : Jet(F)) (v : E × ℝ) :=
  fullMatrix (transverse q clock J) (offset q clock J XH) (T,s,c,k) v

/-- Apply the uniform matrix bound to actual fields and the actual
joint readout. The assumptions on bounded representatives precede all
differentiation of this readout. -/
theorem uniform_symbols
    (hq : ContDiff ℝ ∞ q) (hc : ContDiff ℝ ∞ clock)
    {O : Set A} (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O))
    (hX : ContDiffOn ℝ ∞ XH (univ ×ˢ O))
    {U : Set (Jet(F) × E)} (ho : IsOpen U)
    (hu : ∀ p : Par(C), ∀ v ∈ U, (p,v) ∈ jointDomain q O)
    {K : Set (Jet(F))} (hK : IsCompact K)
    {ρ : ℝ} (hρ : 0 < ρ) (hD : K ×ˢ ball (0 : E) ρ ⊆ U)
    (c : C)
    (hRep : ∀ {T s S z : ℝ}, Represents T s S z → ∀ k ∈ K,
      ∀ σ ∈ Icc (-1 : ℝ) 1,
      let p := (s,T,T+σ,c)
      let p' := (z,S,S+σ,Real.exp (S-T) • c)
      (∀ x : E, (fun y ↦ q (p,y)) =ᶠ[𝓝 (k.1,x)] fun y ↦ q (p',y)) ∧
      (∀ a : A, (J ∘ translateSource) ((p,clock k.1),a) =
        (J ∘ translateSource) ((p',clock k.1),a)) ∧
      (∀ a : A, (XH ∘ translateSource) ((p,clock k.1),a) =
        (XH ∘ translateSource) ((p',clock k.1),a))) :
    ∃ r : ℝ, 0 < r ∧ r < ρ ∧ r < 1 ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ T : ℝ, 0 ≤ T → ∀ s : ℝ, ∀ k ∈ K,
      ∀ v ∈ closedBall (0 : E × ℝ) r, ∀ w ∈ closedBall (0 : E × ℝ) r,
        ‖jetMatrix q clock J XH T s c k v - jetMatrix q clock J XH T s c k w‖ ≤ L * ‖v-w‖ := by
  let r := min ρ 1 / 2
  have hp := lt_min hρ zero_lt_one
  have hr : r < min ρ 1 := half_lt_self hp
  have h₀ : r < ρ := hr.trans_le (min_le_left _ _)
  have h₁ : r < 1 := hr.trans_le (min_le_right _ _)
  have ha (a : Args) (hk : a.1.2.2.2 ∈ K) (hv : a.2 ∈ closedBall 0 r) :
      (a.1.2.2.2,a.2.1) ∈ U :=
    hD ⟨hk,mem_ball_zero_iff.mpr (((norm_fst_le a.2).trans
      (mem_closedBall_zero_iff.mp hv)).trans_lt h₀)⟩
  have hs (a : Args) := smooth_symbols q clock J XH hq hc hJ hX ho hu (a := a)
  refine ⟨r,half_pos hp,h₀,h₁,uniform_all_necks hK
    (transverse q clock J) (offset q clock J XH)
    (fun a hk hv ↦ (hs a (ha a hk hv)).1)
    (fun a hk hv ↦ (hs a (ha a hk hv)).2) c ?_ h₁⟩
  intro T s S z h k hk v hv
  obtain ⟨hg,hj,hx⟩ := hRep h k hk v.2 hv
  exact match_symbols q clock J XH hq (s,T,T+v.2,c) (z,S,S+v.2,Real.exp (S-T) • c)
    k v.1 (hg v.1) hj hx

end JainFirst.Unconditional.HomotopyFibreCoefficient
