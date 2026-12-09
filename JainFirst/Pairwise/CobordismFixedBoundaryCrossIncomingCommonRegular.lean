module

public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingFreeVisit
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointCommonRegularSelection

/-! A trace-chosen window supplies the visits needed for a single finite
compatible family on any supplied finite collection of original
cross-incoming zero-H centres. Their original state Fredholmness and the
split planar equation near the graph are inputs, not conclusions. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace EdgeCircleLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local instance crossIncomingCommonRegularFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A compact support strictly inside the physical time interval stays
out of one pair of positive time collars, even in a noncompact target. -/
theorem cobordismFixedBoundary_support_inside_timeCollars
    {X : Type*} [TopologicalSpace X] {K : Set (ℝ × X)} (hK : IsCompact K)
    (ht : ∀ q ∈ K, q.1 ∈ Ioo (0 : ℝ) 1) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ q ∈ K, q.1 ∈ Ioo ε (1 - ε) := by
  rcases K.eq_empty_or_nonempty with hEmpty | hne
  · exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by simp [hEmpty]⟩
  let f (q : ℝ × X) := min q.1 (1 - q.1)
  have hc : Continuous f := continuous_fst.min (continuous_const.sub continuous_fst)
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have hp (p : ℝ × X) (h : p ∈ K) : 0 < f p :=
    lt_min (ht p h).1 (sub_pos.mpr (ht p h).2)
  let ε := min (f q) (1 / 2) / 2
  have εpos : 0 < ε := half_pos (lt_min (hp q hq) (by norm_num))
  have εhalf : ε < 1 / 2 := by
    have hh := min_le_right (f q) (1 / 2)
    dsimp [ε]
    linarith
  have εf : ε < f q := by
    have hh := min_le_left (f q) (1 / 2)
    have hpos := hp q hq
    dsimp [ε]
    linarith
  refine ⟨ε, ⟨εpos, εhalf⟩, fun p hpK ↦ ?_⟩
  have hh : ε < f p := εf.trans_le (hmin hpK)
  have hlt : ε < min p.1 (1 - p.1) := hh
  exact ⟨(lt_min_iff.mp hlt).1, by linarith [(lt_min_iff.mp hlt).2]⟩

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N W B₀ B₁ H₀ H₁ N₀ N₁ κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  [Fintype κ]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I

/-- Choose one positive planar radius before the lower graph, datum or
centres. Every finite collection of actual cross-incoming Fredholm centres
of the same literal zero-H datum then admits one compatible finite
perturbation family. Its support is inside the trace window, and it is
unchanged on a whole common open neighbourhood of the lower graph, both
full chord graphs and two positive time collars. The same family has
arbitrarily small common regular parameters in the retained original
local charts. This says nothing about a global family or same-end strips. -/
theorem exists_cobordismFixedBoundary_crossIncoming_commonRegularParameters
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ → ℝ), Continuous σ →
      ∀ (P' : Set (Pair × N)) (rest : Set N)
      {form : SmoothTwoForm IM M} (hform : form.IsNondegenerate)
      (A : StripData form),
      (∀ t x, A.hamiltonian (t, x) = 0) →
      ∀ {U : Set ℂ}, IsOpen U → {w : ℂ | w.im = σ w.re} ⊆ U →
      (let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
       ∀ (t : ℝ) (x : M), π x ∈ U → ∀ v : TangentSpace IM x,
         mvfderiv IM π x (A.complexStructure.tangentEndomorphism (t, x) v) =
           Complex.I * mvfderiv IM π x v) →
      ∀ {i : SmoothEmbedding IM 𝓘(ℝ, W) ∞ M W}
        {j₀ : SmoothEmbedding I₀ IM ∞ N₀ M} {j₁ : SmoothEmbedding I₁ IM ∞ N₁ M}
        (centres : κ → CobordismFixedBoundaryFiniteJointNativeCentre A i j₀ j₁
          (cobordismFixedBoundaryLower σ P') (cobordismFixedBoundaryUpper hR rest)),
      (∀ k,
        ((centres k).input.val chordStart).1.1.im = 0 ∧
          ((centres k).output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
        ((centres k).output.val chordStart).1.1.im = 0 ∧
          ((centres k).input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
      (∀ k, (centres k).data.linearization.IsFredholm) →
      ∀ {margin : ℝ}, 0 < margin →
      let O := cobordismFixedBoundary_crossIncomingFreeWindow (N := N) C R σ
      ∃ (spans : ∀ k, CobordismFixedBoundaryFiniteJointLocalSpan (centres k) hform O)
        (D : CobordismFixedBoundaryFiniteJointCommonFamily centres spans margin)
        (ε : ℝ) (V : Set (ℝ × M)), ε ∈ Ioo (0 : ℝ) (1 / 2) ∧ IsOpen V ∧
        (∀ q : ℝ × M, q ∉ O ∨ q.1 ∉ Ioo ε (1 - ε) → q ∈ V) ∧
        (∀ a q, q ∈ V → (D.family a).complexStructure.tangentEndomorphism q =
          A.complexStructure.tangentEndomorphism q) ∧
        Nonempty D.CommonRegularSelection := by
  obtain ⟨C,hC,hVisit⟩ := exists_cobordismFixedBoundary_crossIncomingFreeWindow
    (N := N) (I := I) hR hsmall
  refine ⟨C,hC,?_⟩
  intro σ hσ P' rest form hform A hZero U hU hGraph hJ i j₀ j₁ centres hEnds hFred margin hm
  let O := cobordismFixedBoundary_crossIncomingFreeWindow (N := N) C R σ
  have hO : IsOpen O := isOpen_cobordismFixedBoundary_crossIncomingFreeWindow C R hσ
  have hEndHit (k : κ) :
      (∀ out t, (centres k).endGraphPoint out t ∉ O) ∧
      ∃ z ∈ openStrip, (z.2, stripMap (centres k).strip.map z) ∈ O :=
    hVisit σ P' rest A (centres k).strip hZero hU hGraph hJ (hEnds k)
  have hNonstationary (k : κ) : (centres k).strip.Nonstationary := by
    apply cobordismFixedBoundary_crossFibre_nonstationary hR σ P' rest A hZero
    intro he
    have he' := congrArg Complex.im he
    have hpos : 0 < 8 * R * horizontalTraceRotation.im :=
      mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
    rcases hEnds k with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;> rw [ha,hb] at he' <;> linarith
  obtain ⟨S,D,hSel⟩ :=
    exists_cobordismFixedBoundary_finiteJoint_commonRegularParameters_atVisits centres
      hform hO hZero hNonstationary hFred (fun k ↦ (hEndHit k).1) (fun k ↦ (hEndHit k).2) hm
  obtain ⟨ε,hε,hTime⟩ := cobordismFixedBoundary_support_inside_timeCollars D.commonSupport_compact
    (fun q hq ↦ (D.commonSupport_subset hq).1)
  refine ⟨S,D,ε,D.commonSupportᶜ,hε,D.commonSupport_compact.isClosed.isOpen_compl,?_,?_,hSel⟩
  · rintro q (h | h) hq
    · exact h (D.commonSupport_subset hq)
    · exact h (hTime q hq)
  · intro a q hq
    exact D.frozen a q (Or.inr hq)

end JainFirst.Pairwise
