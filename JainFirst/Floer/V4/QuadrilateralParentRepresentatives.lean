module

public import JainFirst.Floer.V4.QuadrilateralStableConsistency
public import JainFirst.Floer.V4.MarkedParentTransport
import all JainFirst.Floer.TwoInputFloerGeometry
import all JainFirst.Floer.StablePerturbationDescent
import all JainFirst.Floer.V4.TwoInputStableConsistency
import all JainFirst.Floer.V4.TriangleSewingConsistency
import all JainFirst.Floer.V4.Coherence
import all JainFirst.NativeInterface.V2.QuadrilateralComponentCoverage
import all JainFirst.NativeInterface.V2.QuadrilateralEndpointRecovery
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Transport the same triangular V4 limits to arbitrary marked quadrilateral parents. -/

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2 NativeInterface.V2.CommonOutputSewing

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

set_option backward.isDefEq.respectTransparency false

private def chosenNormalizedParent (d : PolygonDomain 3) : NormalizedDomain 3 := by
  classical
  exact if h : d ∈ NormalizedDomain 3 then ⟨d, h⟩ else stableNormalizedDomain (by decide) d

private def chosenParentGauge (d : PolygonDomain 3) : DiscAutomorphism := by
  classical
  exact if d ∈ NormalizedDomain 3 then DiscAutomorphism.refl else stableNormalizer (by decide) d

private theorem chosenParentGauge_marks (d : PolygonDomain 3) (j : Fin 4) :
    (chosenParentGauge d).toFun (d.puncture j) = (chosenNormalizedParent d).val.puncture j := by
  classical
  by_cases h : d ∈ NormalizedDomain 3
  · rw [chosenParentGauge, chosenNormalizedParent, ite_eq_left h, dite_eq_left h]
    rfl
  · rw [chosenParentGauge, chosenNormalizedParent, ite_eq_right h, dite_eq_right h]
    exact stableNormalizer_puncture _ d j

private theorem chosenParentGauge_sides (d : PolygonDomain 3) (j : Fin 4) :
    (chosenParentGauge d).toFun '' d.side j = (chosenNormalizedParent d).val.side j := by
  classical
  by_cases h : d ∈ NormalizedDomain 3
  · rw [chosenParentGauge, chosenNormalizedParent, ite_eq_left h, dite_eq_left h]
    exact image_id (d.side j)
  · rw [chosenParentGauge, chosenNormalizedParent, ite_eq_right h, dite_eq_right h]
    exact stableNormalizer_image_side _ d j

private theorem chosenParentGauge_inv_sides (d : PolygonDomain 3) (j : Fin 4) :
    (chosenParentGauge d).invFun '' (chosenNormalizedParent d).val.side j = d.side j := by
  rw [← chosenParentGauge_sides d j]
  exact (chosenParentGauge d).inverse.1.image_image' (fun _ hz ↦ (d.side_subset_surface j hz).1)

private theorem chosenParentData_values (P : O → O → StripData form) (X : Fin 4 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (interior : ∀ d : NormalizedDomain 3, PolygonData d.val form) (d : PolygonDomain 3) :
    let g := chosenParentGauge d
    let Q := twoInputQuadrilateralPolygonData P X J hJ interior d
    let N := twoInputQuadrilateralPolygonData P X J hJ interior (chosenNormalizedParent d).val
    (∀ z ∈ closedDisc, ∀ x v, Q.hamiltonianForm z x v =
      N.hamiltonianForm (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z v)) ∧
    (∀ j p, (Q.endChart j).toFun p = g.invFun ((N.endChart j).toFun p)) ∧
    (∀ z, Q.complexStructure z = N.complexStructure (g.toFun z)) := by
  dsimp only
  classical
  by_cases hd : d ∈ NormalizedDomain 3
  · rw [chosenParentGauge, chosenNormalizedParent, ite_eq_left hd, dite_eq_left hd]
    refine ⟨?_, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    intro z hz x v
    let Q := twoInputQuadrilateralPolygonData P X J hJ interior d
    change Q.hamiltonianForm z x v = Q.hamiltonianForm z x (fderivWithin ℝ (id : ℂ → ℂ) closedDisc z v)
    rw [fderivWithin_id (DiscAutomorphism.uniqueDiffOn_closedDisc z hz)]
    rfl
  · rw [chosenParentGauge, chosenNormalizedParent, ite_eq_right hd, dite_eq_right hd,
      twoInputQuadrilateralPolygonData, dite_eq_right hd]
    rw [twoInputQuadrilateralPolygonData_normalized]
    unfold descendStablePolygonData
    refine ⟨fun z _ x v ↦ PolygonData.pullback_form_apply _ _ _ z x v, ?_, ?_⟩
    · exact fun j p ↦ PolygonData.pullback_endChart_apply _ _ _ j p
    · exact fun z ↦ PolygonData.pullback_complexStructure _ _ _ z

private theorem twoInputCanonicalParentCharts
    (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (s v : Fin 2) (X : Fin 4 → O) (params : ℕ → SewingParameters 1 0)
    (hp : ∀ k, SewingPositive (params k)) :
    let D := twoInputFloerGeometry P J hJ degree interior
    let π := quadrilateralEndpointCluster s v
    let T := twoInputTrianglePolygonData P (quadrilateralComponentLabels s X v) J hJ
    ∀ j, (∀ l, π l = π j → l = j) → (j = 0 ↔ π j = 0) → ∀ k,
      EqOn ((D.polygonData 3 X (quadrilateralEndpointChart s (params k)).val).endChart j).toFun
        ((quadNormalizedGauge s v (params k) (hp k)).toFun ∘ (T.endChart (π j)).toFun)
        (endHalfStrip (decide (j = 0))) := by
  dsimp only
  fin_cases s
  · intro j hj _ k p _
    have hv := (oneNodeCluster_singleton_iff v j).1 hj
    have he : oneNodeCluster v j = oneNodeEndMark j := hv ▸ oneNodeCluster_endMark j
    change (((twoInputFloerGeometry P J hJ degree interior).polygonData 3 X
      (oneNodeParentDomain (params k))).endChart j).toFun p =
      (oneNodeSewingGauge v (params k)).toFun
        (((twoInputTrianglePolygonData P (quadrilateralComponentLabels 0 X v) J hJ).endChart
          (oneNodeCluster v j)).toFun p)
    rw [twoInputFloerGeometry_firstParent P J hJ degree interior X _ (hp k),
      twoInputFirstParentPolygonData_endChart, twoInputFirstParentEndChart_apply,
      twoInputTrianglePolygonData_endChart, he, ← hv]
  · intro j hj _ k p _
    have hv := (secondInputCluster_singleton_iff v j).1 hj
    have he : secondInputCluster v j = secondInputEndMark j := hv ▸ secondInputCluster_endMark j
    change (((twoInputFloerGeometry P J hJ degree interior).polygonData 3 X
      (secondInputSewingChart (params k)).val).endChart j).toFun p =
      (quadNormalizedGauge 1 v (params k) (hp k)).toFun
        (((twoInputTrianglePolygonData P (quadrilateralComponentLabels 1 X v) J hJ).endChart
          (secondInputCluster v j)).toFun p)
    rw [secondInputSewingChart_apply_of_positive _ (hp k),
      twoInputFloerGeometry_secondParent P J hJ degree interior X _ (hp k),
      secondInputParentPolygonData_endChart, secondInputParentEndChart_apply,
      twoInputTrianglePolygonData_endChart, he, ← hv]
    rfl

/-- The actual same-geometry triangular V4 result for completely arbitrary
four-marked parents and limiting triangle representatives. -/
theorem twoInputFloerGeometry_quadrilateralStableConsistency_marked
    (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (X : Fin 4 → O) (Y : Fin 3 → O) (ds : ℕ → PolygonDomain 3) (d : PolygonDomain 2)
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3) (hφ : ComponentLimit X Y ds d φ π) :
    StableComponentConvergence (twoInputFloerGeometry P J hJ degree interior) X Y ds d φ π := by
  let D := twoInputFloerGeometry P J hJ degree interior
  let nd (k : ℕ) := chosenNormalizedParent (ds k)
  let es (k : ℕ) := (nd k).val
  let A (k : ℕ) := chosenParentGauge (ds k)
  let φ' (k : ℕ) := (φ k).trans (A k)
  have hp (k : ℕ) (i : Fin 4) := chosenParentGauge_marks (ds k) i
  have hs (k : ℕ) (i : Fin 4) : MapsTo (A k).toFun ((ds k).side i) ((es k).side i) :=
    fun z hz ↦ chosenParentGauge_sides (ds k) i ▸ mem_image_of_mem _ hz
  have hφ' : ComponentLimit X Y es d φ' π := hφ.change_marked_parents A hp hs
  have hvalue (k : ℕ) := chosenParentData_values P X J hJ (interior X) (ds k)
  have hN := twoInputFloerGeometry_quadrilateralStableConsistency P J hJ degree interior X Y es
    (fun k ↦ (nd k).property) d φ' π hφ'
  refine ⟨?_, ?_⟩
  · obtain ⟨s, params, hparams, hzero, _⟩ := quadrilateralEndpointChart_recovers X Y nd d φ' π hφ'
    obtain ⟨posParams, hpos, hpeq⟩ := quadPositiveTail (hparams.mono fun _ hk ↦ hk.1)
    have htail : (fun k ↦ (quadrilateralEndpointChart s (posParams k)).val) =ᶠ[atTop] es := by
      filter_upwards [hparams, hpeq] with k hk he
      rw [← he]
      exact congrArg Subtype.val hk.2
    have hlim := hzero.congr' hpeq
    have hmodel := componentLimit_changeParentsEventually htail.symm hφ'
    obtain ⟨v, rfl, rfl⟩ := quadEndpointComponent_identified s X Y posParams hpos hlim d φ' π hmodel
    let f := triangleNormalizer d
    let ψ (k : ℕ) := quadNormalizedGauge s v (posParams k) (hpos k)
    let ψorig (k : ℕ) := (f.trans (ψ k)).trans (A k).symm
    have hψ := componentLimit_changeParentsEventually htail (quadChosenComponentLimit s X posParams hpos hlim v)
    have hψ' := componentLimit_changeRepresentative f (triangleNormalizer_puncture d)
      (fun i _ hz ↦ triangleNormalizer_image_side d i ▸ mem_image_of_mem _ hz) hψ
    have hinv (k : ℕ) (i : Fin 4) : MapsTo (A k).invFun ((es k).side i) ((ds k).side i) :=
      fun z hz ↦ chosenParentGauge_inv_sides (ds k) i ▸ mem_image_of_mem _ hz
    have hψorig : ComponentLimit X (quadrilateralComponentLabels s X v) ds d ψorig
        (quadrilateralEndpointCluster s v) :=
      hψ'.change_marked_parents (fun k ↦ (A k).symm) (fun k ↦ (A k).inv_puncture (hp k)) hinv
    refine inheritedEndConsistency_of_canonical_charts (by decide : 1 ≤ 1) D X _ ds d ψorig φ _ hψorig hφ ?_
    intro j hj htype
    let π := quadrilateralEndpointCluster s v
    let T := twoInputTrianglePolygonData P (quadrilateralComponentLabels s X v) J hJ
    have hb : decide (π j = 0) = decide (j = 0) := decide_eq_decide.mpr htype.symm
    have hc := twoInputCanonicalParentCharts P J hJ degree interior s v X posParams hpos j hj htype
    filter_upwards [htail] with k hk p hpp
    have hpp' : p ∈ endHalfStrip (decide (π j = 0)) := hb.symm ▸ hpp
    have htri : f.toFun (((D.polygonData 2 (quadrilateralComponentLabels s X v) d).endChart (π j)).toFun p) =
        (T.endChart (π j)).toFun p := by
      rw [show D.polygonData 2 (quadrilateralComponentLabels s X v) d = preparedTriangleRepresentative T d
        from twoInputFloerGeometry_triangle P J hJ degree interior _ d]
      exact preparedTriangleRepresentative_chart T d (π j) hpp'
    have hck := hc k hpp
    rw [hk] at hck
    have hv := (hvalue k).2.1 j p
    change (((D.polygonData 3 X (ds k)).endChart j).toFun p) =
      (A k).invFun (((D.polygonData 3 X (es k)).endChart j).toFun p) at hv
    rw [hv, hck]
    change (A k).invFun ((ψ k).toFun ((T.endChart (π j)).toFun p)) =
      (A k).invFun ((ψ k).toFun (f.toFun
        (((D.polygonData 2 (quadrilateralComponentLabels s X v) d).endChart (π j)).toFun p)))
    rw [htri]
  · intro x₀ K hK hKS r
    obtain ⟨hform, hstructure⟩ := hN.2 x₀ K hK hKS r
    constructor
    · intro v hv
      refine (hform v hv).congr (Eventually.of_forall fun k p hpK ↦ ?_)
      apply iteratedFDerivWithin_congr _ (hKS hpK) r
      intro q hq
      have hz : q.1 ∈ closedDisc := hq.1.1
      let x := (extChartAt I x₀).symm q.2
      have hpz := (φ k).mapsTo_closed hz
      have hEQ := (hvalue k).1 ((φ k).toFun q.1) hpz x (fderivWithin ℝ (φ k).toFun closedDisc q.1 v)
      simp only [componentHamiltonian, ← PolygonData.hamiltonianForm_apply]
      change (D.polygonData 3 X (es k)).hamiltonianForm ((A k).toFun ((φ k).toFun q.1)) x
        (fderivWithin ℝ ((A k).toFun ∘ (φ k).toFun) closedDisc q.1 v) =
        (D.polygonData 3 X (ds k)).hamiltonianForm ((φ k).toFun q.1) x
          (fderivWithin ℝ (φ k).toFun closedDisc q.1 v)
      rw [(φ k).fderivWithin_closedDisc_comp (A k) hz, ContinuousLinearMap.comp_apply]
      exact hEQ.symm
    · refine hstructure.congr (Eventually.of_forall fun k p hpK ↦ ?_)
      apply iteratedFDerivWithin_congr _ (hKS hpK) r
      intro q _
      have h := (hvalue k).2.2 ((φ k).toFun q.1)
      change (D.polygonData 3 X (ds k)).complexStructure ((φ k).toFun q.1) =
        (D.polygonData 3 X (es k)).complexStructure ((A k).toFun ((φ k).toFun q.1)) at h
      unfold componentStructure
      rw [show (φ' k).toFun q.1 = (A k).toFun ((φ k).toFun q.1) from rfl, ← h]

end JainFirst.Floer.V4
