module

public import JainFirst.Floer.GraphDiscPiDomain
public import JainFirst.NativeInterface.V2.Tube
import all JainFirst.Floer.GraphDiscPiDomain
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.NativeInterface.V2.Tube
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Literal finite graph-product native disc tubes

The original finite indexed native completion has a continuous value
reader obtained from its actual factor readers. A finite family of
literal factor tubes then yields one tube on the entire indexed product,
with a positive common radius and a dense represented smooth core. The
physical map is the unchanged pointwise family of the factor maps.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "D" => (Fin 0 → ℝ)
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

variable {P : ι → ℂ → Submodule ℝ E}

local notation "G" => graphDiscPiDomainEquiv (p := p) P

/-- The exact continuous value readout in the whole original graph
completion. Each insertion acts on the original finite tangent model. -/
def graphDiscPiValue (v : (i : ι) → W(P i) →L[ℝ] C(closedDisc, E)) :
    W(graphDiscPiPlanes P) →L[ℝ] C(closedDisc, ι → E) :=
  ∑ i, ((ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i).compLeftContinuous ℝ closedDisc).comp
    ((v i).comp ((ContinuousLinearMap.proj i).comp (G).toContinuousLinearMap))

@[simp] theorem graphDiscPiValue_apply (v : (i : ι) → W(P i) →L[ℝ] C(closedDisc, E))
    (x : W(graphDiscPiPlanes P)) (z : closedDisc) (i : ι) :
    graphDiscPiValue v x z i = v i (G x i) z := by
  simp [graphDiscPiValue]

/-- A represented whole raw jet projects to the literal represented
factor jets in the original measure. -/
theorem graphDiscPi_represented (x : W(graphDiscPiPlanes P)) {ξ : ℂ → ι → E}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (x.val : ℂ → (ι → E) × (ι → E) × (ι → E)) =ᵐ[μ] jet ξ) (i : ι) :
    ((G x i).val : ℂ → E × E × E) =ᵐ[μ] jet (fun z ↦ ξ z i) := by
  rw [graphDiscPiDomainEquiv_val]
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
    compactDiscRawSlotMapLp_represented
      (ContinuousLinearMap.proj i : (ι → E) →L[ℝ] E) x.val hξ hraw

/-- A whole graph vector is represented by a genuine smooth raw jet
exactly when each of its actual factor readers is so represented. -/
theorem graphDiscPi_represented_iff (x : W(graphDiscPiPlanes P)) :
    (∃ ξ : ℂ → ι → E, ContDiffOn ℝ ∞ ξ closedDisc ∧
      (x.val : ℂ → (ι → E) × (ι → E) × (ι → E)) =ᵐ[μ] jet ξ) ↔
    ∀ i, ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ closedDisc ∧
      ((G x i).val : ℂ → E × E × E) =ᵐ[μ] jet ξ := by
  constructor
  · rintro ⟨ξ, hξ, hraw⟩ i
    exact ⟨fun z ↦ ξ z i, (contDiffOn_pi.1 hξ) i, graphDiscPi_represented x hξ hraw i⟩
  · intro h
    choose ξ hξ hraw using h
    let η : ℂ → ι → E := fun z i ↦ ξ i z
    have hη : ContDiffOn ℝ ∞ η closedDisc := contDiffOn_pi.2 hξ
    refine ⟨η, hη, ?_⟩
    have hi (i : ι) : ∀ᵐ z ∂μ,
        compactDiscRawSlotMap (ContinuousLinearMap.proj i) (x.val z) = jet (ξ i) z := by
      have h := hraw i
      rw [graphDiscPiDomainEquiv_val] at h
      filter_upwards [compactDiscRawSlotMapLp_ae (ContinuousLinearMap.proj i) x.val, h]
        with z hz hr
      exact hz.symm.trans hr
    have hz : ∀ᵐ z ∂μ, z ∈ closedDisc := by
      unfold surfaceMeasure
      exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
    filter_upwards [Filter.eventually_all.2 hi, hz] with z hi hz
    have hproj (i : ι) : compactDiscRawSlotMap (ContinuousLinearMap.proj i) (x.val z) =
        compactDiscRawSlotMap (ContinuousLinearMap.proj i) (jet η z) := by
      rw [compactDiscRawSlotMap_jet (ContinuousLinearMap.proj i) hη hz]
      exact hi i
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (hproj i)
    · apply Prod.ext
      · funext i
        exact congrArg (fun v ↦ v.2.1) (hproj i)
      · funext i
        exact congrArg (fun v ↦ v.2.2) (hproj i)

variable {H M : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

/-- The physical whole graph map uses the original map of each factor
at the same source point and the actual completed factor coordinate. -/
def graphDiscPiMap (m : (i : ι) → W(P i) → ℂ → M) :
    W(graphDiscPiPlanes P) → ℂ → ι → M :=
  fun x z i ↦ m i (G x i) z

/-- Construct one literal finite-radius tube for a nonempty finite
family of original native disc factors. All source completions, maps,
smooth cores and represented raw jets are retained unchanged. -/
theorem exists_graphDiscPi_tubularRealization [Nonempty ι]
    {U C : (i : ι) → Set W(P i)}
    (hU : ∀ i, IsOpen (U i)) (h0 : ∀ i, 0 ∈ C i)
    (hC : ∀ i, C i ⊆ U i) (hD : ∀ i, U i ⊆ closure (C i))
    {m : (i : ι) → W(P i) → ℂ → M}
    (hT : ∀ i, TubularChartRealization (I := I) closedDisc μ p jet
      (ContinuousLinearMap.id ℝ _) W(P i).subtypeL (fun _ ↦ (0 : D)) (U i) (C i) (m i)) :
    ∃ U₀ core : Set W(graphDiscPiPlanes P),
      IsOpen U₀ ∧ 0 ∈ core ∧ core ⊆ U₀ ∧ U₀ ⊆ closure core ∧
      (∀ x ∈ U₀, ∀ i, G x i ∈ U i) ∧
      (∀ x ∈ core, ∀ i, G x i ∈ C i) ∧
      TubularChartRealization (I := ModelWithCorners.pi fun _ : ι ↦ I)
        closedDisc μ p jet (ContinuousLinearMap.id ℝ _) W(graphDiscPiPlanes P).subtypeL
        (fun _ ↦ (0 : D)) U₀ core (graphDiscPiMap m) := by
  choose v t r hr hRead hCore hSmooth hMap hInj using hT
  let r₀ := Finset.univ.inf' Finset.univ_nonempty r
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).2 fun i _ ↦ hr i
  have hri (i : ι) : r₀ ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
  let U₀ := G ⁻¹' Set.pi Set.univ (fun i ↦ U i ∩ (v i) ⁻¹' ball 0 r₀)
  let core := U₀ ∩ G ⁻¹' Set.pi Set.univ C
  have ho : IsOpen U₀ := (isOpen_set_pi Set.finite_univ (fun i _ ↦
    (hU i).inter (isOpen_ball.preimage (v i).continuous))).preimage (G).continuous
  have hread (x : W(graphDiscPiPlanes P)) (hx : x ∈ U₀) (i : ι) : G x i ∈ U i :=
    (hx i (Set.mem_univ i)).1
  have hzero : (0 : W(graphDiscPiPlanes P)) ∈ core := by
    constructor
    · intro i hi
      rw [(G).map_zero]
      refine ⟨hC i (h0 i), ?_⟩
      change (v i) 0 ∈ ball 0 r₀
      rw [(v i).map_zero]
      exact mem_ball_self hr₀
    · intro i hi
      rw [(G).map_zero]
      exact h0 i
  have hd : U₀ ⊆ closure core := by
    intro x hx
    apply ho.inter_closure
    refine ⟨hx, (G).toHomeomorph.isOpenMap.preimage_closure_subset_closure_preimage ?_⟩
    exact mem_closure_pi.2 (fun i _ ↦ hD i (hread x hx i))
  refine ⟨U₀, core, ho, hzero, inter_subset_left, hd, hread,
    fun x hx i ↦ hx.2 i (Set.mem_univ i), graphDiscPiValue v,
    (fun z i ↦ t i (z.1, z.2.1, z.2.2 i)), r₀, hr₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ x hξ hraw z
    funext i
    rw [graphDiscPiValue_apply]
    exact hRead i (fun z ↦ ξ z i) (G x i) ((contDiffOn_pi.1 hξ) i)
      (graphDiscPi_represented x hξ hraw i) z
  · intro x hx
    exact (graphDiscPi_represented_iff x).2 fun i ↦ hCore i (G x i) (hx.2 i (Set.mem_univ i))
  · apply contMDiffOn_pi_iff.2
    intro i
    have hs : ContDiff ℝ ∞ (fun z : D × ℂ × (ι → E) ↦ (z.1, z.2.1, z.2.2 i)) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        ((ContinuousLinearMap.proj i : (ι → E) →L[ℝ] E).contDiff.comp contDiff_snd.snd))
    refine (hSmooth i).comp hs.contMDiff.contMDiffOn ?_
    rintro z ⟨⟨x, hx, hp⟩, hz, hv⟩
    exact ⟨⟨G x i, hread x hx i, hp⟩, hz, ((norm_le_pi_norm z.2.2 i).trans_lt hv).trans_le (hri i)⟩
  · intro x hx z
    constructor
    · apply (pi_norm_lt_iff hr₀).2
      intro i
      rw [graphDiscPiValue_apply]
      exact (ContinuousMap.norm_coe_le_norm _ z).trans_lt
        (mem_ball_zero_iff.1 (hx i (Set.mem_univ i)).2)
    · funext i
      change m i (G x i) z = t i (0, z, graphDiscPiValue v x z i)
      rw [graphDiscPiValue_apply]
      exact (hMap i (G x i) (hread x hx i) z).2
  · intro x hx z hz a ha b hb he
    funext i
    apply hInj i (G x i) (hread x hx i) z hz
    · exact mem_ball_zero_iff.2 (((norm_le_pi_norm a i).trans_lt
        (mem_ball_zero_iff.1 ha)).trans_le (hri i))
    · exact mem_ball_zero_iff.2 (((norm_le_pi_norm b i).trans_lt
        (mem_ball_zero_iff.1 hb)).trans_le (hri i))
    · exact congrFun he i

end JainFirst.NativeInterface.V2
