module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeFactor
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsPhysicalReadout
public import JainFirst.Unconditional.ContinuationData.PerturbationCore

/-! The exact local homeomorphism, with the Fredholm input for its only
analytic inverse-topology step made explicit. There is no translation
quotient and no a priori compact restriction on the native carrier. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationData JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {E H M A Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
  (S : SpatialStripTube I (M := M) δ planes) (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
  (a₀ : Λ) {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (u : ContinuationStrip (family.data a₀) lower upper input output)
  (ι : C(M,A))

local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4
local notation "Maps" => C(Square, M)
local notation "Values" => (Point →ᵇ E)

variable (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))

local notation "Ψ" => S.spatialRelativeSection background U hU a₀ G F hG hF 1
local notation "L" => S.spatialLinearization background U hU (fun x ↦ G (a₀,x)) (fun x ↦ F (a₀,x))
  (contDiffOn_coeff_freeze a₀ hG) (contDiffOn_coeff_freeze a₀ hF)

omit [NormedSpace ℝ A] in
/-- The selected joint weighted zero set and the entire native continuation
carrier are locally homeomorphic, at the same parameter and exact map,
provided the displayed original fixed-state derivative has closed range
and finite kernel. The
open neighbourhoods lie in the two original ambient topologies. -/
theorem exists_continuation_nativeZero_homeomorph_of_closedRange_finiteKer
    (hδ : 0 ≤ δ) (hMap : S.map 0 = u.map)
    (hBg : background ∈ boundedCompositionDomain U)
    (hClosed : IsClosed (LinearMap.range (L : W →ₗ[ℝ] Y) : Set Y))
    (hFinite : FiniteDimensional ℝ (LinearMap.ker (L : W →ₗ[ℝ] Y)))
    (hRecover : ∀ r > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ a (v : ContinuationStrip (family.data a) lower upper input output),
        (∀ z ∈ closedStrip, ‖ι (stripMap v.map z) - ι (stripMap u.map z)‖ ≤ η) →
        ∃ x ∈ S.region, ‖S.fullBoundedValue x‖ < r ∧ S.map x = v.map ∧ Ψ (x,a) = 0)
    (hNative : ∀ x ∈ S.region, ∀ a, Ψ (x,a) = 0 →
      ∃ v : ContinuationStrip (family.data a) lower upper input output, v.map = S.map x)
    (hRead : ∃ (r : ℝ) (O : Set Maps), 0 < r ∧ IsOpen O ∧ u.map ∈ O ∧
      ∃ read : O → Values, Continuous read ∧
        ∀ x ∈ S.region, ‖S.fullBoundedValue x‖ < r → ∀ hx : S.map x ∈ O,
          read ⟨S.map x,hx⟩ = S.fullBoundedValue x) :
    ∃ (N : Set (W × Λ)) (P : Set (Λ × Maps)), IsOpen N ∧ (0,a₀) ∈ N ∧
      IsOpen P ∧ (a₀,u.map) ∈ P ∧
      ∃ e : {x : W × Λ // x ∈ N ∧ Ψ x = 0} ≃ₜ
        {q : Λ × Maps // q ∈ P ∧
          ∃ v : ContinuationStrip (family.data q.1) lower upper input output, v.map = q.2},
      ∀ x, (e x).val = (x.val.2, S.map x.val.1) := by
  let : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
  obtain ⟨B, A', hB, hA, hB₀, hFactor⟩ :=
    S.exists_relativeSection_value_factorization background U hU a₀ G F hG hF hBg 1
  obtain ⟨rr, hrr, _, hEmbedding⟩ := exists_isEmbedding_value_parameter_on_relative_zeros
    L S.fullBoundedValue hClosed hFinite
    (S.fullBoundedValue_injective hδ).injOn B A'
    (ball (0 : Values) S.radius ×ˢ (univ : Set Λ)) (isOpen_ball.prod isOpen_univ)
    ⟨mem_ball_self S.radius_pos,mem_univ _⟩ hB hA hB₀
  obtain ⟨r₀,O₀,hr₀,hO₀,hCenter,read,hCont,hReadEq⟩ := hRead
  let r := min r₀ rr
  have hr : 0 < r := lt_min hr₀ hrr
  obtain ⟨η,hη,hCoverage⟩ := hRecover r hr
  let post : Maps → C(Square, A) := ContinuousMap.comp ι
  let V : Set Maps := O₀ ∩ post ⁻¹' ball (post u.map) η
  have hV : IsOpen V := hO₀.inter (isOpen_ball.preimage (ContinuousMap.continuous_postcomp ι))
  have huV : u.map ∈ V := ⟨hCenter,mem_ball_self hη⟩
  let P : Set (Λ × Maps) := ball a₀ r ×ˢ V
  have hP : IsOpen P := isOpen_ball.prod hV
  let physical (x : W × Λ) : Λ × Maps := (x.2, S.map x.1)
  let readPair (x : W × Λ) := (S.fullBoundedValue x.1,x.2)
  have hc : Continuous readPair := (S.fullBoundedValue.continuous.comp continuous_fst).prodMk continuous_snd
  let N : Set (W × Λ) := ((S.region ×ˢ univ) ∩ physical ⁻¹' P) ∩ readPair ⁻¹' ball (0,a₀) r
  have hp : ContinuousOn physical (S.region ×ˢ univ) :=
    continuous_snd.continuousOn.prodMk
      (S.continuousOn_map.comp continuous_fst.continuousOn (fun _ hx ↦ hx.1))
  have hN : IsOpen N :=
    (hp.isOpen_inter_preimage (S.region_isOpen.prod isOpen_univ) hP).inter (isOpen_ball.preimage hc)
  have hAt : (0,a₀) ∈ N := by
    have hMapV : S.map (0 : W) ∈ V := hMap.symm ▸ huV
    refine ⟨⟨⟨S.zero_mem_region,mem_univ _⟩,mem_ball_self hr,hMapV⟩,?_⟩
    change (S.fullBoundedValue (0 : W),a₀) ∈ ball (0,a₀) r
    rw [_root_.map_zero]
    exact mem_ball_self hr
  refine ⟨N,P,hN,hAt,hP,⟨mem_ball_self hr,huV⟩,?_⟩
  let State := {x : W × Λ // x ∈ N ∧ Ψ x = 0}
  let Native := {q : Λ × Maps // q ∈ P ∧
    ∃ v : ContinuationStrip (family.data q.1) lower upper input output, v.map = q.2}
  have hIn : {x : W × Λ | x ∈ N ∧ Ψ x = 0} ⊆
      {x | readPair x ∈ ball (0,a₀) rr ∧ B (readPair x) x.1 + A' (readPair x) = 0} := by
    intro x hx
    exact ⟨ball_subset_ball (min_le_right _ _) hx.1.2, (hFactor x).symm.trans hx.2⟩
  let f (x : State) : Native :=
    ⟨physical x.val,x.property.1.1.2,hNative x.val.1 x.property.1.1.1.1 x.val.2 x.property.2⟩
  have hf : Continuous f :=
    (hp.comp_continuous continuous_subtype_val (fun x : State ↦ x.property.1.1.1)).subtype_mk _
  let readN (y : Native) : Values × Λ :=
    (read ⟨y.val.2, y.property.1.2.1⟩,y.val.1)
  have hReadN : Continuous readN :=
    (hCont.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).prodMk
      (continuous_fst.comp continuous_subtype_val)
  have hEq : readN ∘ f = fun x : State ↦ readPair x.val := by
    funext x
    have hrx : ‖S.fullBoundedValue x.val.1‖ < r₀ := by
      have hh := (mem_ball.mp x.property.1.2)
      change dist (S.fullBoundedValue x.val.1,x.val.2) (0,a₀) < r at hh
      rw [Prod.dist_eq, dist_zero_right, max_lt_iff] at hh
      exact hh.1.trans_le (min_le_left _ _)
    exact Prod.ext (hReadEq x.val.1 x.property.1.1.1.1 hrx x.property.1.1.2.2.1) rfl
  have hComp : IsEmbedding (readN ∘ f) := hEq.symm ▸
    hEmbedding.comp (IsEmbedding.inclusion hIn)
  have hEmb : IsEmbedding f := IsEmbedding.of_comp hf hReadN hComp
  have hSurj : Surjective f := by
    intro y
    obtain ⟨v,hv⟩ := y.property.2
    have hNear (z : Point) (_ : z ∈ closedStrip) :
        ‖ι (stripMap v.map z) - ι (stripMap u.map z)‖ ≤ η := by
      have hm : dist (post y.val.2) (post u.map) < η := y.property.1.2.2
      have hh := (ContinuousMap.dist_apply_le_dist
        (f := post y.val.2) (g := post u.map) (stripParameter z.1, chordParameter z.2)).trans hm.le
      simpa only [post, ContinuousMap.comp_apply, dist_eq_norm, stripMap, hv] using hh
    obtain ⟨x,hx,hxr,hxm,hxz⟩ := hCoverage y.val.1 v hNear
    have hp' : physical (x,y.val.1) ∈ P := by
      change (y.val.1,S.map x) ∈ P
      rw [hxm,hv]
      exact y.property.1
    have hObs : readPair (x,y.val.1) ∈ ball (0,a₀) r := by
      apply mem_ball.mpr
      change dist (S.fullBoundedValue x,y.val.1) (0,a₀) < r
      rw [Prod.dist_eq, dist_zero_right, max_lt_iff]
      exact ⟨hxr,y.property.1.1⟩
    refine ⟨⟨(x,y.val.1),⟨⟨⟨hx,mem_univ _⟩,hp'⟩,hObs⟩,hxz⟩,?_⟩
    exact Subtype.ext (Prod.ext rfl (hxm.trans hv))
  refine ⟨hEmb.toHomeomorphOfSurjective hSurj,?_⟩
  intro x
  rw [IsEmbedding.toHomeomorphOfSurjective_apply]

end JainFirst.NativeInterface.V2.SpatialStripTube
