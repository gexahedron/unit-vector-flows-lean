module

public import JainFirst.NativeInterface.V2.CommonOutputSewingSurface
public import JainFirst.NativeInterface.V2.OneNodeClusterLabels
public import JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.CommonOutputSewing
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.ComponentAngleConvergence
import all JainFirst.Floer.V4.Coherence

/-! Classify actual stable component limits in the common-output second-input chart. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer MarkedAffineSplice EdgeContraction

set_option backward.isDefEq.respectTransparency false

private theorem childCoordinate (r : ℝ) (hr : 0 < r) (i : Fin 2) :
    (childAffine normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr).apply
      (finiteCoordinate normalizedTriangle i) =
      b + secondInputDilation r hr * (finiteCoordinate normalizedTriangle i - a) := by
  change (affine r hr).scale * _ + (affine r hr).offset = _
  rw [affine_offset]
  change secondInputDilation r hr * _ + (b - secondInputDilation r hr * a) = _
  ring

private theorem rawCoordinates (r : ℝ) (hr : 0 < r) :
    mergedCoordinate normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr =
      ![a, b, b + secondInputDilation r hr * (b - a)] := by
  let e := spliceInputEquiv (1 : Fin 2) childArity
  let l : {i : Fin 2 // i ≠ 1} := ⟨0, by decide⟩
  have h0 : e (.inl l) = (0 : Fin 3) := rfl
  have h1 : e (.inr (0 : Fin 2)) = (1 : Fin 3) := rfl
  have h2 : e (.inr (1 : Fin 2)) = (2 : Fin 3) := rfl
  funext i
  fin_cases i
  · change mergedCoordinate normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr 0 = a
    rw [← h0]
    change sourceMark normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr
      (e.symm (e (.inl l))) = _
    rw [Equiv.symm_apply_apply]
    exact coordinate_first
  · change mergedCoordinate normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr 1 = b
    rw [← h1]
    change sourceMark normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr
      (e.symm (e (.inr (0 : Fin 2)))) = _
    rw [Equiv.symm_apply_apply]
    change (childAffine normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr).apply
      (finiteCoordinate normalizedTriangle (0 : Fin 2)) = _
    rw [childCoordinate, coordinate_first]
    change b + secondInputDilation r hr * (a - a) = b
    simp
  · change mergedCoordinate normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr 2 = _
    rw [← h2]
    change sourceMark normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr
      (e.symm (e (.inr (1 : Fin 2)))) = _
    rw [Equiv.symm_apply_apply]
    change (childAffine normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr).apply
      (finiteCoordinate normalizedTriangle (1 : Fin 2)) = _
    rw [childCoordinate, coordinate_second]
    rfl

private theorem rawAngles (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    (rawSecondInputParent r hr hr').angle =
      ![0, boundaryCayleyAngle a, boundaryCayleyAngle b,
        boundaryCayleyAngle (b + secondInputDilation r hr * (b - a))] := by
  funext i
  refine Fin.cases rfl (fun j ↦ ?_) i
  change boundaryCayleyAngle (mergedCoordinate normalizedTriangle normalizedTriangle
    (1 : Fin 2) childArity r hr j) = _
  rw [rawCoordinates]
  fin_cases j <;> rfl

/-- The normalized parameter of the moving marked point in the second-input chart. -/
def secondInputNormalizedScale (r : ℝ) (hr : 0 < r) : ℝ :=
  secondInputDilation r hr / (1 + secondInputDilation r hr)

/-- The common-source chart gives the same moving mark set as the reflected
interval, with a changed normalized scale. -/
theorem secondInputParent_movingAngle (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    (secondInputParent r hr hr').val.angle 2 =
      boundaryCayleyAngle (boundaryCayleyCoordinate (4 * Real.pi / 3) -
        secondInputNormalizedScale r hr * oneNodeCayleyGap) := by
  let D := rawSecondInputParent r hr hr'
  let B := frameTriangle (by decide : 2 ≤ 3) D
  let s := secondInputDilation r hr
  have ha := rawAngles r hr hr'
  have h1 : triangleCayleyCoordinate B 1 = a := by
    change boundaryCayleyCoordinate (D.angle 1 - D.angle 0) = a
    rw [ha]
    change boundaryCayleyCoordinate (boundaryCayleyAngle a - 0) = a
    rw [sub_zero, boundaryCayleyCoordinate_angle]
  have h3 : triangleCayleyCoordinate B 2 = b + s * (b - a) := by
    change boundaryCayleyCoordinate (D.angle 3 - D.angle 0) = _
    rw [ha]
    change boundaryCayleyCoordinate (boundaryCayleyAngle (b + s * (b - a)) - 0) = _
    rw [sub_zero, boundaryCayleyCoordinate_angle]
  have h2 : sourceCoordinate D 2 = b := by
    change boundaryCayleyCoordinate (D.angle 2 - D.angle 0) = b
    rw [ha]
    change boundaryCayleyCoordinate (boundaryCayleyAngle b - 0) = b
    rw [sub_zero, boundaryCayleyCoordinate_angle]
  have hnorm1 : triangleCayleyCoordinate normalizedTriangle 1 = a := coordinate_first
  have hnorm2 : triangleCayleyCoordinate normalizedTriangle 2 = b := coordinate_second
  change normalizedAngle (by decide : 2 ≤ 3) D 2 = _
  rw [normalizedAngle, ite_eq_right (by decide : (2 : Fin 4) ≠ 0)]
  change boundaryCayleyAngle
    (triangleGaugeScale B normalizedTriangle * sourceCoordinate D 2 + triangleGaugeShift B normalizedTriangle) = _
  congr 1
  rw [h2, triangleGaugeShift, hnorm1, triangleGaugeScale, hnorm1, hnorm2, h1, h3]
  have hpos : 0 < 1 + s := by linarith [secondInputDilation_pos r hr]
  have hf : b + s * (b - a) - a = (1 + s) * (b - a) := by ring
  rw [hf]
  change (b - a) / ((1 + s) * (b - a)) * b + (a - (b - a) / ((1 + s) * (b - a)) * a) =
    b - s / (1 + s) * (b - a)
  field_simp [hpos.ne', sub_ne_zero.mpr a_lt_b.ne']
  ring

private theorem secondInputNormalizedScale_pos (r : ℝ) (hr : 0 < r) :
    0 < secondInputNormalizedScale r hr := by
  unfold secondInputNormalizedScale
  exact div_pos (secondInputDilation_pos r hr) (by linarith [secondInputDilation_pos r hr])

private theorem secondInputNormalizedScale_tendsto (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (hzero : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k ↦ secondInputNormalizedScale (r k) (hr k)) atTop (𝓝 0) := by
  have hs : Tendsto (fun k ↦ secondInputDilation (r k) (hr k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k ↦ (secondInputDilation_pos (r k) (hr k)).le)
      (fun k ↦ secondInputDilation_le_two_mul (r k) (hr k))
    simpa only [mul_zero] using hzero.const_mul 2
  have h := hs.div ((tendsto_const_nhds (x := (1 : ℝ))).add hs) (by norm_num : 1 + (0 : ℝ) ≠ 0)
  rw [zero_div] at h
  exact h.congr (fun _ ↦ rfl)

/-- The corresponding parameter of the reflected first-input chart. -/
def secondInputReflectedParameter (s : ℝ) : ℝ := -Real.log (1 - 4 * s)

private theorem reflectedParameter_pos {s : ℝ} (hs : 0 < s) (hsmall : s < 1 / 4) :
    0 < secondInputReflectedParameter s :=
  neg_pos.mpr (Real.log_neg (by linarith) (by linarith))

private theorem oneNodeScale_reflectedParameter {s : ℝ} (hsmall : s < 1 / 4) :
    oneNodeScale (secondInputReflectedParameter s) = s := by
  unfold oneNodeScale secondInputReflectedParameter
  rw [neg_neg, Real.exp_log (by linarith)]
  ring

/-- The new gauge choice retains the reflected chart's marked parent for the
corresponding normalized parameter. The component maps may differ. -/
theorem secondInputParent_eq_reflected (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hsmall : secondInputNormalizedScale r hr < 1 / 4) :
    (secondInputParent r hr hr').val =
      oneNodeSecondParentDomain (oneNodeParameter (secondInputReflectedParameter (secondInputNormalizedScale r hr))) := by
  let s := secondInputNormalizedScale r hr
  have hp := reflectedParameter_pos (secondInputNormalizedScale_pos r hr) hsmall
  let d := secondInputParent r hr hr'
  let e := oneNodeSecondParentDomain (oneNodeParameter (secondInputReflectedParameter s))
  have hN := oneNodeSecondParentDomain_normalized (oneNodeParameter (secondInputReflectedParameter s))
  apply domain_eq_of_reflection_angles
  funext i
  fin_cases i
  · exact d.property.1.trans hN.1.symm
  · exact (d.property.2.2 1 rfl).trans (hN.2.2 1 rfl).symm
  · change d.val.angle 2 = e.angle 2
    have he : e.angle 2 = boundaryCayleyAngle
        (TwoEdgeCorner.movingRight (oneNodeScale (secondInputReflectedParameter s))) :=
      TwoEdgeCorner.rightMergedDomain_movingAngle (secondInputReflectedParameter s) hp
    rw [secondInputParent_movingAngle, he, oneNodeScale_reflectedParameter hsmall]
    rfl
  · exact d.property.2.1.trans hN.2.1.symm

private theorem secondInputParent_reflected_sequence
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr' : ∀ k, r k < 1 / 2)
    (hzero : Tendsto r atTop (𝓝 0)) :
    ∃ seq : ℕ → SewingParameters 1 0, (∀ k, SewingPositive (seq k)) ∧
      Tendsto seq atTop (𝓝 (oneNodeParameter 0)) ∧
      ∀ᶠ k in atTop, (secondInputParent (r k) (hr k) (hr' k)).val = oneNodeSecondParentDomain (seq k) := by
  let s (k : ℕ) := secondInputNormalizedScale (r k) (hr k)
  have hs : Tendsto s atTop (𝓝 0) := secondInputNormalizedScale_tendsto r hr hzero
  have hsmall : ∀ᶠ k in atTop, s k < 1 / 4 := hs.eventually (Iio_mem_nhds (by norm_num))
  let t (k : ℕ) := if s k < 1 / 4 then secondInputReflectedParameter (s k) else 1
  have ht (k : ℕ) : 0 < t k := by
    unfold t
    split
    · next h => exact reflectedParameter_pos (secondInputNormalizedScale_pos (r k) (hr k)) h
    · exact one_pos
  have hcont : ContinuousAt secondInputReflectedParameter (0 : ℝ) := by
    have harg : Continuous (fun x : ℝ ↦ 1 - 4 * x) := by fun_prop
    have hlog : ContinuousAt (Real.log ∘ fun x : ℝ ↦ 1 - 4 * x) 0 :=
      (Real.continuousAt_log (by norm_num : 1 - 4 * (0 : ℝ) ≠ 0)).comp
        (f := fun x : ℝ ↦ 1 - 4 * x) (x := 0) harg.continuousAt
    exact hlog.neg
  have hparam : Tendsto (fun k ↦ secondInputReflectedParameter (s k)) atTop (𝓝 0) := by
    have h := hcont.tendsto.comp hs
    simpa only [Function.comp_def, secondInputReflectedParameter, mul_zero, sub_zero, Real.log_one, neg_zero] using h
  have htzero : Tendsto t atTop (𝓝 0) := hparam.congr' <| hsmall.mono fun k hk ↦ (ite_eq_left hk).symm
  refine ⟨fun k ↦ oneNodeParameter (t k), fun k _ ↦ ht k,
    continuous_oneNodeParameter.continuousAt.tendsto.comp htzero, ?_⟩
  filter_upwards [hsmall] with k hk
  simp only [t, hk, ite_true]
  exact secondInputParent_eq_reflected (r k) (hr k) (hr' k) hk

private theorem componentLimit_changeParentsEventually {O : Type} {n m : ℕ}
    {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
    {ds es : ℕ → PolygonDomain (n + 1)} (hds : ds =ᶠ[atTop] es)
    {d : PolygonDomain (m + 1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}
    (h : V4.ComponentLimit X Y ds d φ π) : V4.ComponentLimit X Y es d φ π := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro i
    apply (h.2.2.1 i).congr'
    filter_upwards [hds] with k hk
    rw [hk]
  · intro i z hz
    filter_upwards [hds, h.2.2.2 i z hz] with k hk hj
    rwa [← hk]

/-- The repeated cluster is at the second root input or the child output. -/
@[expose] def secondInputCluster (v : Fin 2) : Fin 4 → Fin 3 :=
  reflectTriangleIndex ∘ oneNodeCluster v ∘ reflectQuadrilateralIndex

private theorem reflect_triangleLabelPair {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    (![reflectDiscLabels X, reflectDiscLabels Y] : Fin 2 → Fin 3 → O) v = reflectDiscLabels (![X, Y] v) := by
  fin_cases v <;> rfl

/-- Along the actual common-source second-input chart, a stable component
limit must have three marked points. -/
theorem secondInputComponentLimit_arity_eq_triangle {O : Type} {m : ℕ} (hm : 1 ≤ m)
    (X Y : Fin 3 → O) (Z : Fin (m + 2) → O)
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr' : ∀ k, r k < 1 / 2)
    (hzero : Tendsto r atTop (𝓝 0)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2))
    (h : V4.ComponentLimit (oneNodeSecondParentLabels X Y) Z
      (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) d φ π) : m = 1 := by
  have hcard : m + 2 ≤ 4 := by
    simpa using Fintype.card_le_of_surjective π h.1
  have hne : m ≠ 2 := by
    intro hm'
    subst m
    let ds (k : ℕ) := (secondInputParent (r k) (hr k) (hr' k)).val
    let e := stableNormalizedDomain (by decide : 2 ≤ 3) d
    have hlim : Tendsto ds atTop (𝓝 e.val) := normalizedParents_tendsto_of_componentLimit_same_arity
      (by decide : 1 ≤ 2) _ _ ds d φ π h (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).property)
    have hang : Continuous (fun q : Domain 3 ↦ q.angle 2) :=
      (continuous_apply 2).comp (show Continuous (fun q : Domain 3 ↦ q.angle) from continuous_induced_dom)
    have hnum : Tendsto (fun k ↦ b - secondInputNormalizedScale (r k) (hr k) * (b - a)) atTop (𝓝 b) := by
      simpa only [zero_mul, sub_zero] using (tendsto_const_nhds (x := b)).sub
        ((secondInputNormalizedScale_tendsto r hr hzero).mul_const (b - a))
    have hdeg : Tendsto (fun k ↦ (ds k).angle 2) atTop (𝓝 (4 * Real.pi / 3)) := by
      have hθ := (continuous_boundaryCayleyAngle.tendsto b).comp hnum
      rw [boundaryCayleyAngle_b] at hθ
      exact hθ.congr fun k ↦ (secondInputParent_movingAngle (r k) (hr k) (hr' k)).symm
    exact (normalizedQuadrilateral_angle_two e).2.ne (tendsto_nhds_unique ((hang.tendsto _).comp hlim) hdeg)
  omega

/-- The second-input cluster map and the ordered label tuple are determined
for every actual marked triangle representative. -/
theorem secondInputTriangleComponentLimit_recovers {O : Type}
    (X Y Z : Fin 3 → O) (hleft : X 1 = Y 0) (hright : X 2 = Y 2)
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr' : ∀ k, r k < 1 / 2)
    (hzero : Tendsto r atTop (𝓝 0))
    (d : PolygonDomain 2) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (h : V4.ComponentLimit (oneNodeSecondParentLabels X Y) Z
      (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) d φ π) :
    ∃ v : Fin 2, π = secondInputCluster v ∧ Z = ![X, Y] v := by
  obtain ⟨seq, hp, hseq, hparents⟩ := secondInputParent_reflected_sequence r hr hr' hzero
  let F := triangleNormalizer d
  let g (k : ℕ) := F.symm.trans (φ k)
  let second (k : ℕ) : NormalizedDomain 3 :=
    ⟨oneNodeSecondParentDomain (seq k), oneNodeSecondParentDomain_normalized (seq k)⟩
  have hn : V4.ComponentLimit (oneNodeSecondParentLabels X Y) Z
      (fun k ↦ (second k).val) normalizedTriangle g π := by
    refine componentLimit_changeRepresentative F.symm (triangleNormalizer_inv_puncture d) ?_
      (componentLimit_changeParentsEventually hparents h)
    intro i z hz
    exact triangleNormalizer_inv_image_side d i ▸ mem_image_of_mem _ hz
  have href := reflectQuadrilateral_componentLimit second g π hn
  have hdom (k : ℕ) : (reflectQuadrilateral (second k)).val = oneNodeParentDomain (seq k) := by
    change (reflectQuadrilateral (reflectQuadrilateral
      ⟨oneNodeParentDomain (seq k), oneNodeParentDomain_normalized (seq k)⟩)).val = _
    rw [reflectQuadrilateral_reflect]
  simp only [reflect_oneNodeSecondParentLabels, hdom] at href
  obtain ⟨v, hcluster, hlabel⟩ := oneNodeNormalizedComponentLimit_recovers
    (reflectDiscLabels X) (reflectDiscLabels Y) (reflectDiscLabels Z) hright hleft seq hp hseq _ _ href
  refine ⟨v, ?_, ?_⟩
  · funext j
    have hh := congrFun hcluster (reflectQuadrilateralIndex j)
    change reflectTriangleIndex (π (reflectQuadrilateralIndex (reflectQuadrilateralIndex j))) =
      oneNodeCluster v (reflectQuadrilateralIndex j) at hh
    rw [reflectQuadrilateralIndex_involutive] at hh
    have he := congrArg reflectTriangleIndex hh
    rw [reflectTriangleIndex_involutive] at he
    exact he
  · rw [reflect_triangleLabelPair] at hlabel
    have hh := congrArg reflectDiscLabels hlabel
    simpa only [reflectDiscLabels_reflectDiscLabels] using hh

end JainFirst.NativeInterface.V2.CommonOutputSewing
