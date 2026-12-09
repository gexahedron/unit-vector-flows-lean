module

public import JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
The normalized pentagon chart is the compatible pair of its left and right
four-marked subdomains. The existing one-edge inverses recover its two positive
coordinates independently.
-/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.TwoEdgeCorner

open Floer

set_option backward.isDefEq.respectTransparency false

private def leftIndices : Fin 4 → Fin 5 := ![0,1,2,4]
private def rightIndices : Fin 4 → Fin 5 := ![0,1,3,4]

private theorem leftIndices_mono : StrictMono leftIndices := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [leftIndices]

private theorem rightIndices_mono : StrictMono rightIndices := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rightIndices]

private def restrictQuadrilateral (d : NormalizedDomain 4) (f : Fin 4 → Fin 5)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f 1 = 1) (hl : f (Fin.last 3) = Fin.last 4) : NormalizedDomain 3 := by
  let e : Domain 3 := ⟨d.val.angle ∘ f, fun i ↦ d.val.angle_nonneg _, fun i ↦ d.val.angle_lt _, d.val.ordered.comp hf⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · change d.val.angle (f 0) = 0
    rw [h0, d.property.1]
  · change d.val.angle (f (Fin.last 3)) = 4 * Real.pi / 3
    rw [hl, d.property.2.1]
  · intro i hi
    have he : i = 1 := Fin.ext hi
    subst i
    change d.val.angle (f 1) = 2 * Real.pi / 3
    rw [h1]
    exact d.property.2.2 1 rfl

private theorem continuous_restrictQuadrilateral (f : Fin 4 → Fin 5)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f 1 = 1) (hl : f (Fin.last 3) = Fin.last 4) :
    Continuous (fun d : NormalizedDomain 4 ↦ restrictQuadrilateral d f hf h0 h1 hl) := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  change Continuous (fun d : NormalizedDomain 4 ↦ d.val.angle (f i))
  exact (continuous_apply (f i)).comp ((show Continuous (fun d : Domain 4 ↦ d.angle) from continuous_induced_dom).comp
    continuous_subtype_val)

/-- Keep the output, the two left marks and the rightmost mark. -/
def leftQuadrilateral (d : NormalizedDomain 4) : NormalizedDomain 3 :=
  restrictQuadrilateral d leftIndices leftIndices_mono rfl rfl rfl

/-- Keep the output, the leftmost mark and the two right marks. -/
def rightQuadrilateral (d : NormalizedDomain 4) : NormalizedDomain 3 :=
  restrictQuadrilateral d rightIndices rightIndices_mono rfl rfl rfl

private theorem continuous_leftQuadrilateral : Continuous leftQuadrilateral :=
  continuous_restrictQuadrilateral _ _ _ _ _

private theorem continuous_rightQuadrilateral : Continuous rightQuadrilateral :=
  continuous_restrictQuadrilateral _ _ _ _ _

private theorem domain_eq_of_angles {n : ℕ} {d e : Domain n} (h : d.angle = e.angle) : d = e := by
  cases d
  cases e
  cases h
  rfl

private theorem quadrilaterals_determine_parent {d e : NormalizedDomain 4}
    (hl : leftQuadrilateral d = leftQuadrilateral e) (hr : rightQuadrilateral d = rightQuadrilateral e) : d = e := by
  apply Subtype.ext
  apply domain_eq_of_angles
  funext i
  have hL (j : Fin 4) : (leftQuadrilateral d).val.angle j = (leftQuadrilateral e).val.angle j :=
    congrArg (fun q : NormalizedDomain 3 ↦ q.val.angle j) hl
  have hR (j : Fin 4) : (rightQuadrilateral d).val.angle j = (rightQuadrilateral e).val.angle j :=
    congrArg (fun q : NormalizedDomain 3 ↦ q.val.angle j) hr
  fin_cases i
  · exact hL 0
  · exact hL 1
  · exact hL 2
  · exact hR 2
  · exact hL 3

private def normalizedParent (p : SewingParameters 2 0) : NormalizedDomain 4 :=
  ⟨parentDomain p, parentDomain_normalized p⟩

private theorem leftQuadrilateral_parent {p : SewingParameters 2 0} (hp : SewingPositive p) :
    leftQuadrilateral (normalizedParent p) = oneNodeSewingChart (oneNodeParameter (p.1 0)) := by
  apply Subtype.ext
  apply domain_eq_of_angles
  let d := leftQuadrilateral (normalizedParent p)
  let e := oneNodeSewingChart (oneNodeParameter (p.1 0))
  change d.val.angle = e.val.angle
  funext i
  fin_cases i
  · exact d.property.1.trans e.property.1.symm
  · exact (d.property.2.2 1 rfl).trans (e.property.2.2 1 rfl).symm
  · change (parentDomain p).angle 2 = (leftMergedDomain (p.1 0)).angle 2
    rw [parentDomain_positive hp, leftMergedDomain_movingAngle _ (hp 0)]
    rfl
  · exact d.property.2.1.trans e.property.2.1.symm

private theorem rightQuadrilateral_parent {p : SewingParameters 2 0} (hp : SewingPositive p) :
    rightQuadrilateral (normalizedParent p) = oneNodeSecondSewingChart (oneNodeParameter (p.1 1)) := by
  apply Subtype.ext
  apply domain_eq_of_angles
  let d := rightQuadrilateral (normalizedParent p)
  let e := oneNodeSecondSewingChart (oneNodeParameter (p.1 1))
  change d.val.angle = e.val.angle
  funext i
  fin_cases i
  · exact d.property.1.trans e.property.1.symm
  · exact (d.property.2.2 1 rfl).trans (e.property.2.2 1 rfl).symm
  · change (parentDomain p).angle 3 = (rightMergedDomain (p.1 1)).angle 2
    rw [parentDomain_positive hp, rightMergedDomain_movingAngle _ (hp 1)]
    rfl
  · exact d.property.2.1.trans e.property.2.1.symm

private def chartTarget : Set (NormalizedDomain 4) :=
  leftQuadrilateral ⁻¹' oneNodeSewingChart.target ∩ rightQuadrilateral ⁻¹' oneNodeSecondSewingChart.target

private theorem parent_mem_chartTarget {p : SewingParameters 2 0} (hp : SewingPositive p) :
    normalizedParent p ∈ chartTarget := by
  change leftQuadrilateral (normalizedParent p) ∈ oneNodeSewingChart.target ∧
    rightQuadrilateral (normalizedParent p) ∈ oneNodeSecondSewingChart.target
  rw [leftQuadrilateral_parent hp, rightQuadrilateral_parent hp]
  exact ⟨oneNodeSewingChart.map_source (firstParameter_pos (hp 0)),
    oneNodeSecondSewingChart.map_source (firstParameter_pos (hp 1))⟩

private def inverseCoordinates (d : NormalizedDomain 4) : SewingParameters 2 0 :=
  parameter ((oneNodeSewingChart.symm (leftQuadrilateral d)).1 0)
    ((oneNodeSecondSewingChart.symm (rightQuadrilateral d)).1 0)

private theorem inverseCoordinates_pos {d : NormalizedDomain 4} (hd : d ∈ chartTarget) :
    SewingPositive (inverseCoordinates d) := by
  have hl := oneNodeSewingChart.map_target hd.1
  have hr := oneNodeSecondSewingChart.map_target hd.2
  intro i
  fin_cases i
  · exact hl 0
  · exact hr 0

private theorem parameter_coordinates (p : SewingParameters 2 0) : parameter (p.1 0) (p.1 1) = p := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · exact Subsingleton.elim _ _

private theorem inverseCoordinates_left_inv {p : SewingParameters 2 0} (hp : SewingPositive p) :
    inverseCoordinates (normalizedParent p) = p := by
  unfold inverseCoordinates
  rw [leftQuadrilateral_parent hp, rightQuadrilateral_parent hp,
    oneNodeSewingChart.left_inv (firstParameter_pos (hp 0)), oneNodeSecondSewingChart.left_inv (firstParameter_pos (hp 1))]
  exact parameter_coordinates p

private theorem inverseCoordinates_right_inv {d : NormalizedDomain 4} (hd : d ∈ chartTarget) :
    normalizedParent (inverseCoordinates d) = d := by
  have hp := inverseCoordinates_pos hd
  apply quadrilaterals_determine_parent
  · rw [leftQuadrilateral_parent hp]
    have hparam : oneNodeParameter ((inverseCoordinates d).1 0) = oneNodeSewingChart.symm (leftQuadrilateral d) := by
      change oneNodeParameter ((oneNodeSewingChart.symm (leftQuadrilateral d)).1 0) = _
      exact oneNodeParameter_parameter (oneNodeSewingChart.symm (leftQuadrilateral d))
    rw [hparam, oneNodeSewingChart.right_inv hd.1]
  · rw [rightQuadrilateral_parent hp]
    have hparam : oneNodeParameter ((inverseCoordinates d).1 1) = oneNodeSecondSewingChart.symm (rightQuadrilateral d) := by
      change oneNodeParameter ((oneNodeSecondSewingChart.symm (rightQuadrilateral d)).1 0) = _
      exact oneNodeParameter_parameter (oneNodeSecondSewingChart.symm (rightQuadrilateral d))
    rw [hparam, oneNodeSecondSewingChart.right_inv hd.2]

private theorem continuousOn_normalizedParent : ContinuousOn normalizedParent {p | SewingPositive p} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  let S := {p : SewingParameters 2 0 // SewingPositive p}
  change Continuous (fun p : S ↦ (parentDomain p.val).angle i)
  have heq : (fun p : S ↦ (parentDomain p.val).angle i) = (fun p : S ↦
      (pentagon (scale p.val 0) (scale p.val 1) (scale_pos p.property 0) (scale_pos p.property 1)
        (scale_lt p.val 0) (scale_lt p.val 1)).angle i) := by
    funext p
    rw [parentDomain_positive p.property]
  rw [heq]
  have hScale (e : Fin 2) : Continuous (fun p : S ↦ scale p.val e) :=
    contDiff_oneNodeScale.continuous.comp ((continuous_apply e).comp (continuous_fst.comp continuous_subtype_val))
  have hL : Continuous movingMark := continuous_const.add (continuous_id.mul continuous_const)
  have hR : Continuous movingRight := continuous_const.sub (continuous_id.mul continuous_const)
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_boundaryCayleyAngle.comp (hL.comp (hScale 0))
  · exact continuous_boundaryCayleyAngle.comp (hR.comp (hScale 1))
  · exact continuous_const

private theorem continuous_parameter_pair : Continuous (fun ru : ℝ × ℝ ↦ parameter ru.1 ru.2) := by
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem continuousOn_inverseCoordinates : ContinuousOn inverseCoordinates chartTarget := by
  have hl : ContinuousOn (fun d : NormalizedDomain 4 ↦ oneNodeSewingChart.symm (leftQuadrilateral d)) chartTarget :=
    oneNodeSewingChart.symm.continuousOn.comp continuous_leftQuadrilateral.continuousOn (fun _ hd ↦ hd.1)
  have hr : ContinuousOn (fun d : NormalizedDomain 4 ↦ oneNodeSecondSewingChart.symm (rightQuadrilateral d)) chartTarget :=
    oneNodeSecondSewingChart.symm.continuousOn.comp continuous_rightQuadrilateral.continuousOn (fun _ hd ↦ hd.2)
  have hcoord : Continuous (fun p : SewingParameters 1 0 ↦ p.1 0) := (continuous_apply 0).comp continuous_fst
  exact continuous_parameter_pair.comp_continuousOn
    ((hcoord.comp_continuousOn hl).prodMk (hcoord.comp_continuousOn hr))

/-- The actual positive two-parameter chart of this pentagon corner. Each
inverse coordinate comes from its exact four-marked subdomain. -/
def sewingChart : OpenPartialHomeomorph (SewingParameters 2 0) (NormalizedDomain 4) where
  toFun := normalizedParent
  invFun := inverseCoordinates
  source := {p | SewingPositive p}
  target := chartTarget
  map_source' _ := parent_mem_chartTarget
  map_target' _ := inverseCoordinates_pos
  left_inv' _ := inverseCoordinates_left_inv
  right_inv' _ := inverseCoordinates_right_inv
  open_source := by
    have h : {p : SewingParameters 2 0 | SewingPositive p} =
        ⋂ i : Fin 2, {p : SewingParameters 2 0 | 0 < p.1 i} := by
      ext p
      simp only [SewingPositive, mem_ofPred_eq, mem_iInter]
    rw [h]
    exact isOpen_iInter_of_finite fun e ↦
      isOpen_lt continuous_const ((continuous_apply e).comp continuous_fst)
  open_target := (oneNodeSewingChart.open_target.preimage continuous_leftQuadrilateral).inter
    (oneNodeSecondSewingChart.open_target.preimage continuous_rightQuadrilateral)
  continuousOn_toFun := continuousOn_normalizedParent
  continuousOn_invFun := continuousOn_inverseCoordinates

theorem sewingChart_source : sewingChart.source = {p | SewingPositive p} := by
  unfold sewingChart
  rfl

theorem sewingChart_value (p : SewingParameters 2 0) : (sewingChart p).val = parentDomain p := by
  unfold sewingChart
  rfl

private def parameterPairHomeomorph : SewingParameters 2 0 ≃ₜ ℝ × ℝ where
  toFun p := (p.1 0, p.1 1)
  invFun p := parameter p.1 p.2
  left_inv := parameter_coordinates
  right_inv _ := rfl
  continuous_toFun := ((continuous_apply 0).comp continuous_fst).prodMk
    ((continuous_apply 1).comp continuous_fst)
  continuous_invFun := continuous_parameter_pair

/-- The entire nonnegative coordinate corner lies in the closure of the positive chart. -/
theorem sewingChart_nonnegative_mem_closure (p : SewingParameters 2 0) (hp : ∀ i, 0 ≤ p.1 i) :
    p ∈ closure sewingChart.source := by
  have h : sewingChart.source = parameterPairHomeomorph ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext q
    change (∀ i : Fin 2, 0 < q.1 i) ↔ 0 < q.1 0 ∧ 0 < q.1 1
    refine ⟨fun hq ↦ ⟨hq 0, hq 1⟩, ?_⟩
    rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1
  rw [h, ← parameterPairHomeomorph.preimage_closure, closure_prod_eq, closure_Ioi]
  exact ⟨hp 0, hp 1⟩

end JainFirst.NativeInterface.V2.TwoEdgeCorner
