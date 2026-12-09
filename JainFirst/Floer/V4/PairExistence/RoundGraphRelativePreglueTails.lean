module

public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphAdaptedChart
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
public import JainFirst.StripGluingChartBounds
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-! Both tails of a broken native graph strip are controlled in the
same actual normalized stationary chord chart. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {V D : Type} [Fintype V] [Fintype D] (G : Graph V D)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart D)
local notation "Eₛ" => (Dart D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (Dart D → UnitSphere)
local notation "hσ" => sphereProductForm_isSymplectic (Dart D)
local notation "J₀" => potentialProductStructure (Dart D)
local notation "P₀" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

local notation "ClosedMap" => PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞
local notation "straight" w => stripMap (chordFlowStraightenedMap (SmoothTwoForm.IsSymplectic.isNondegenerate (hσ)) w)

set_option maxHeartbeats 2300000 in
/-- The graph-relative pair uses the same normalized stationary chart
as the reference height chord, because the Hamiltonian agrees exactly. -/
theorem exists_normalized_roundGraphRelativeChordChart
    (pair : Option V2.Label → Option V2.Label →
      StripData (I := sphereProductModel (Dart D)) (sphereProductForm (Dart D)))
    (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Option V2.Label)
    (g : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)) :
    ∃ (ψ : ClosedMap) (hx : g.val chordStart ∈ ψ.source) (Q₀ Q₁ : Submodule ℝ Eₛ),
      ψ (g.val chordStart) = 0 ∧
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel Iₛ (g.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage (L X) Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow (I := Iₛ) (pair X Y) 0 1 ⁻¹' L Y) Q₁ := by
  let g₀ : HamiltonianChord (I := Iₛ) (P₀ X Y) (L X) (L Y) :=
    ⟨g.val, by
      obtain ⟨h₀,h₁,hs,hv⟩ := g.property
      exact ⟨h₀,h₁,hs,fun t ht ↦ by simpa only [hH X Y] using hv t ht⟩⟩
  obtain ⟨ψ,hx,Q₀,Q₁,hzero,hframe,hlo,hhi⟩ :=
    exists_normalized_roundGraphHeightChordChart G φ X Y g₀
  have hFlow : chordFlow (I := Iₛ) (pair X Y) = chordFlow (I := Iₛ) (P₀ X Y) := by
    funext s t x
    unfold chordFlow chordVectorField
    rw [hH X Y]
  exact ⟨ψ,hx,Q₀,Q₁,hzero,hframe,hlo,hFlow.symm ▸ hhi⟩

set_option maxHeartbeats 4200000 in
/-- One actual closed coordinate ball stays inside the stationary chord
tube where reverse Hamiltonian transport gives the round structure. -/
theorem exists_roundGraphRelativePreglue_round_ball
    (pair : Option V2.Label → Option V2.Label →
      StripData (I := sphereProductModel (Dart D)) (sphereProductForm (Dart D)))
    (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair)
    (X Y : Option V2.Label)
    (g : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
    (ψ : ClosedMap) (hx : g.val chordStart ∈ ψ.source) (hzero : ψ (g.val chordStart) = 0) :
    ∃ r > (0 : ℝ), closedBall (0 : Eₛ) r ⊆ ψ.target ∧
      ∀ t ∈ Width, ∀ y ∈ closedBall (0 : Eₛ) r, ∀ w : Eₛ,
        chordFlowPulledStructure (pair X Y) (hσ).isNondegenerate (ψ.symm y) t w =
          (J₀).toEndomorphism (ψ.symm y) w := by
  obtain ⟨U,hU,hChord,hJ⟩ := hRound X Y g
  let K : Set (ℝ × Eₛ) := (univ : Set ℝ) ×ˢ ψ.target
  let f (q : ℝ × Eₛ) := (q.1,chordFlowChartTube (I := Iₛ) (pair X Y) ψ q)
  have hF : ContinuousOn f K :=
    continuousOn_fst.prodMk (chordFlowChartTube_smooth (pair X Y) (hσ).isNondegenerate ψ).continuousOn
  have hO : IsOpen (K ∩ f ⁻¹' U) := hF.isOpen_inter_preimage (isOpen_univ.prod ψ.open_target) hU
  have hzeroT : (0 : Eₛ) ∈ ψ.target := hzero ▸ ψ.map_source hx
  have hInv : ψ.symm 0 = g.val chordStart := by rw [← hzero]; exact ψ.toPartialEquiv.left_inv hx
  have hContained : Width ×ˢ ({0} : Set Eₛ) ⊆ K ∩ f ⁻¹' U := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t ∈ Width at ht
    have hy' : y = 0 := mem_singleton_iff.mp hy
    subst y
    refine ⟨⟨mem_univ _,hzeroT⟩,?_⟩
    have hc : chordFlow (I := Iₛ) (pair X Y) 0 t (g.val chordStart) = g.val (chordParameter t) := by
      have hpar : (chordParameter t).val = t := congrArg Subtype.val
        (show chordParameter t = ⟨t,ht⟩ from projIcc_of_mem zero_le_one ht)
      simpa only [hpar] using chord_eq_flow (pair X Y) (hσ).isNondegenerate g (chordParameter t)
    change f (t,0) ∈ U
    simpa only [f,chordFlowChartTube,hInv,hc] using hChord t ht
  obtain ⟨O₁,O₂,_,hO₂,hW,hZ,hSub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hContained
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hO₂.mem_nhds (hZ (mem_singleton (0 : Eₛ))))
  have hClose : closedBall (0 : Eₛ) (ε/2) ⊆ O₂ := (closedBall_subset_ball (half_lt_self hε)).trans hBall
  have hSmall : Width ×ˢ closedBall (0 : Eₛ) (ε/2) ⊆ K ∩ f ⁻¹' U :=
    fun q hq ↦ hSub ⟨hW hq.1,hClose hq.2⟩
  have hTarget : closedBall (0 : Eₛ) (ε/2) ⊆ ψ.target := by
    intro y hy
    have ht : (0 : ℝ) ∈ Width := ⟨le_rfl,zero_le_one⟩
    exact (hSmall (show ((0 : ℝ),y) ∈ Width ×ˢ closedBall (0 : Eₛ) (ε/2) from ⟨ht,hy⟩)).1.2
  refine ⟨ε/2,half_pos hε,hTarget,?_⟩
  intro t ht y hy w
  have hY : f (t,y) ∈ U :=
    (hSmall (show (t,y) ∈ Width ×ˢ closedBall (0 : Eₛ) (ε/2) from ⟨ht,hy⟩)).2
  have hY' : (t,chordFlow (I := Iₛ) (pair X Y) 0 t (ψ.symm y)) ∈ U := by
    simpa only [f,chordFlowChartTube] using hY
  exact chordFlowPulledStructure_eq_round_at_height (pair X Y) (roundGraphHeightAxes G φ X Y)
    (roundGraphRelativePair_vectorField G φ pair hH X Y) t (ψ.symm y) (hJ _ hY') w

set_option maxHeartbeats 3800000 in
/-- The positive tail of the left solution and the negative tail of the
right solution decay with one positive rate in a prescribed centered chart. -/
theorem exists_roundGraphRelativePreglue_commonTailC1
    (pair : Option V2.Label → Option V2.Label →
      StripData (I := sphereProductModel (Dart D)) (sphereProductForm (Dart D)))
    (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair)
    (X Y : Option V2.Label)
    {input middle output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)}
    (u : Strip (pair X Y) middle output) (v : Strip (pair X Y) input middle)
    (ψ : ClosedMap) (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0) :
    ∃ κ > (0 : ℝ), ∃ K > (0 : ℝ),
      (∀ᶠ s : ℝ in atTop, ∀ t ∈ Width, (straight u) (s,t) ∈ ψ.source ∧
        ‖ψ ((straight u) (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ (straight u)) closedStrip (s,t)‖ ≤
          K * Real.exp (-(κ*s))) ∧
      (∀ᶠ s : ℝ in atBot, ∀ t ∈ Width, (straight v) (s,t) ∈ ψ.source ∧
        ‖ψ ((straight v) (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ (straight v)) closedStrip (s,t)‖ ≤
          K * Real.exp (κ*s)) := by
  obtain ⟨γ,hγ,hC⟩ := exists_roundGraphRelativePair_uniform_C1 G φ pair hH hRound
  obtain ⟨χ,hu,hu₀,hCu⟩ := hC X Y middle false
  obtain ⟨η,hv,hv₀,hCv⟩ := hC X Y middle true
  let κ := γ/2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  obtain ⟨Ku,hKu,hU⟩ := hCu output u κ hκ hκγ
  obtain ⟨Kv,hKv,hV⟩ := hCv input v κ hκ hκγ
  have hb : Band ⊆ closedStrip := fun _ hz ↦ hz.2
  have hUS := ((chordFlowStraightenedMap_smooth (hσ).isNondegenerate u).of_le (by simp : 1 ≤ ∞)).mono hb
  have hVS := ((chordFlowStraightenedMap_smooth (hσ).isNondegenerate v).of_le (by simp : 1 ≤ ∞)).mono hb
  have hUl := chordFlowStraightened_tendsto_end hσ u false
  have hVl := chordFlowStraightened_tendsto_end hσ v true
  obtain ⟨Bu,hBu,hBu'⟩ := StripGluing.exists_exp_end_bound_changeChart
    χ ψ hu hx hu₀ hzero hUS hUl hKu (fun s ↦ -κ * |s|)
    (hU.mono fun _ hs t ht ↦ (hs t ht).2)
  obtain ⟨Bv,hBv,hBv'⟩ := StripGluing.exists_exp_end_bound_changeChart
    η ψ hv hx hv₀ hzero hVS hVl hKv (fun s ↦ -κ * |s|)
    (hV.mono fun _ hs t ht ↦ (hs t ht).2)
  have hEq : Band = closedStrip := le_antisymm hb (fun _ hz ↦ ⟨mem_univ _,hz⟩)
  refine ⟨κ,hκ,max Bu Bv,hBu.trans_le (le_max_left _ _),?_,?_⟩
  · filter_upwards [hBu',eventually_ge_atTop (0 : ℝ)] with s hs hnon t ht
    refine ⟨(hs t ht).1,?_⟩
    have h := (hs t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_left Bu Bv) (Real.exp_nonneg _))
    simpa only [hEq,abs_of_nonneg hnon,neg_mul] using h
  · filter_upwards [hBv',eventually_le_atBot (0 : ℝ)] with s hs hnon t ht
    refine ⟨(hs t ht).1,?_⟩
    have h := (hs t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_right Bu Bv) (Real.exp_nonneg _))
    simpa only [hEq,abs_of_nonpos hnon,neg_mul_neg] using h

end JainFirst.Floer.V4
