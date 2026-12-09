module

public import JainFirst.PaperFaithful.Pearl2.MorseCup
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveZeroClass
public import JainFirst.PaperFaithful.Pearl2.TrineShearMorse
public import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PaperFaithful.Pearl2.ZeroClass

/-!
# Pure-flow pearl carriers on the trine

For the differential we use the full descending integral curves on the actual
sheared trine, with the two prescribed limits and with their time translations
identified. This is the class-zero carrier in Biran–Cornea § A.2.1, expressed in
the cohomological direction of `MorseAssembly`.

For the product we use three half-line solutions attached at time zero to the
fixed three-marked constant central disc of Biran–Cornea (106). The two input
fields and the output field are all on the actual trine. The output is the same
sheared field as in the differential and in the two-marked disc incidence.
-/

public noncomputable section

open Bundle Filter Function Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.MorseCarriers

set_option backward.isDefEq.respectTransparency false

section CompleteTrajectories

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- A full parametrized gradient trajectory with its two prescribed limits. -/
structure CompleteTrajectory (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (p q : M) where
  curve : ℝ → M
  integralCurve : IsMIntegralCurve curve X
  sourceLimit : Tendsto curve atBot (𝓝 p)
  targetLimit : Tendsto curve atTop (𝓝 q)

namespace CompleteTrajectory

variable {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p q : M}

private theorem ext_curve {a b : CompleteTrajectory X p q} (h : a.curve = b.curve) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Two trajectories represent the same configuration precisely when translated in time. -/
@[expose] def translationSetoid (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (p q : M) :
    Setoid (CompleteTrajectory X p q) where
  r a b := ∃ s : ℝ, ∀ t, a.curve t = b.curve (t + s)
  iseqv := by
    constructor
    · intro a
      exact ⟨0, by simp⟩
    · rintro a b ⟨s, hs⟩
      exact ⟨-s, fun t ↦ by simpa [add_assoc] using (hs (t + -s)).symm⟩
    · rintro a b c ⟨s, hs⟩ ⟨u, hu⟩
      exact ⟨s + u, fun t ↦ by rw [hs t, hu (t + s), add_assoc]⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} (hX : IsAdaptedPseudoGradient f X)

/-- Evaluation at time zero and the complete flow give the two inverse maps. -/
def equivConnectingPoints (p q : M) :
    CompleteTrajectory X p q ≃ ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q) where
  toFun a := ⟨a.curve 0, (hX.mem_unstableSet_inter_stableSet_of_isMIntegralCurve
    a.integralCurve a.sourceLimit a.targetLimit).1⟩
  invFun x := ⟨fun t ↦ hX.flow t x.val, hX.isMIntegralCurve_flow x.val,
    Flow.mem_unstableSet.1 x.property.1, Flow.mem_stableSet.1 x.property.2⟩
  left_inv a := ext_curve (funext (hX.flow_apply_eq_of_isMIntegralCurve a.integralCurve))
  right_inv x := Subtype.ext (hX.flow.map_zero_apply x.val)

/-- Evaluation at time zero intertwines literal time translations with the flow orbit relation. -/
def translationQuotientEquivOrbitQuotient (p q : M) :
    Quotient (translationSetoid X p q) ≃ Quotient (Flow.connectingOrbitSetoid hX.flow p q) := by
  refine Quotient.congr (equivConnectingPoints hX p q) fun a b ↦ ?_
  rw [Flow.connectingOrbitSetoid_apply]
  change (∃ s : ℝ, ∀ t, a.curve t = b.curve (t + s)) ↔
    ∃ s : ℝ, hX.flow s (b.curve 0) = a.curve 0
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, (hX.flow_apply_eq_of_isMIntegralCurve b.integralCurve s).trans (by
      simpa using (hs 0).symm)⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, fun t ↦ ?_⟩
    rw [← hX.flow_apply_eq_of_isMIntegralCurve a.integralCurve t,
      ← hX.flow_apply_eq_of_isMIntegralCurve b.integralCurve (t + s), hX.flow.map_add, hs]

/-- Fix the unary translation gauge by the unique crossing of the middle level. -/
def translationQuotientEquivSlice (p q : M) (hdrop : f q < f p) :
    Quotient (translationSetoid X p q) ≃ hX.morseTrajectorySlice p q := by
  have hpq : p ≠ q := fun h ↦ hdrop.ne (congrArg f h.symm)
  have hmid : f q < (f p + f q) / 2 ∧ (f p + f q) / 2 < f p :=
    ⟨by linarith, by linarith⟩
  let e := (hX.exists_orbitQuotient_homeomorph_levelSlice hpq hmid).choose
  exact (translationQuotientEquivOrbitQuotient hX p q).trans (e.toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ by
      simp only [hX.mem_morseTrajectorySlice, mem_inter_iff, mem_ofPred_eq, and_assoc]))

end CompleteTrajectory
end CompleteTrajectories

/-- The unary pure-flow carrier for the literal sheared trine Morse field. -/
abbrev Unary (i z : Fin 4) := Quotient (CompleteTrajectory.translationSetoid trineShearMorseField
  (trineShearMorsePoint z) (trineShearMorsePoint i))

private theorem trineShearMorsePoint_value (k : Fin 4) :
    trineShearMorseFunction (trineShearMorsePoint k) = (k.val : ℝ) := by
  change rp3Function (trineShearCoordinates (trineShearMorsePoint k)) = (k.val : ℝ)
  rw [trineShearCoordinates_point, rp3_coordinateLine_value]

/-- The entire degree-compatible unary geometric carrier is the slice in `eMorse`. -/
def unaryEquivSlice (i z : Fin 4) (h : i.val + 1 = z.val) :
    Unary i z ≃ trineShearMorseField_adapted.morseTrajectorySlice
      (trineShearMorsePoint z) (trineShearMorsePoint i) :=
  CompleteTrajectory.translationQuotientEquivSlice trineShearMorseField_adapted _ _ (by
    rw [trineShearMorsePoint_value, trineShearMorsePoint_value]
    exact_mod_cast (show i.val < z.val by omega))

/-- Exhaustive two-trajectory enumeration of the actual unary quotient. -/
def unaryEquivBool (i z : Fin 4) (h : i.val + 1 = z.val) : Unary i z ≃ Bool := by
  let k : Fin 3 := ⟨i.val, by omega⟩
  have hi : k.castSucc = i := Fin.ext rfl
  have hz : k.succ = z := Fin.ext h
  refine (unaryEquivSlice i z h).trans ((trineShearMorseSliceEquiv i z).trans ?_)
  simpa only [hi, hz] using rp3SymmetricField_adjacentSliceEquivBool k

/-- Both unparametrized trajectories in a rigid unary fibre survive the quotient. -/
theorem card_unary (i z : Fin 4) (h : i.val + 1 = z.val) : Nat.card (Unary i z) = 2 := by
  simpa using Nat.card_congr (unaryEquivBool i z h)

section HalfTrajectories

variable {M : Type} {s : Set ℝ}

/-- Extend a ray-parametrized map for the ambient derivative and limit APIs. -/
@[expose] def extendCurve (hzero : 0 ∈ s) (curve : s → M) (t : ℝ) : M := by
  classical
  exact if ht : t ∈ s then curve ⟨t, ht⟩ else curve ⟨0, hzero⟩

@[simp] theorem extendCurve_apply (hzero : 0 ∈ s) (curve : s → M) {t : ℝ} (ht : t ∈ s) :
    extendCurve hzero curve t = curve ⟨t, ht⟩ := by
  simp [extendCurve, ht]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- An actual flow edge with time zero at the node and a specified limit at its infinite end.
The stored map has domain only its own ray. -/
structure HalfTrajectory (X : (p : M) → TangentSpace 𝓘(ℝ, E) p) (s : Set ℝ)
    (hzero : 0 ∈ s) (endFilter : Filter ℝ) (node limit : M) where
  curve : s → M
  nodeValue : curve ⟨0, hzero⟩ = node
  integralCurve : IsMIntegralCurveOn (extendCurve hzero curve) X s
  endLimit : Tendsto (extendCurve hzero curve) endFilter (𝓝 limit)

namespace HalfTrajectory

variable {X : (p : M) → TangentSpace 𝓘(ℝ, E) p} {hzero : 0 ∈ s}
  {endFilter : Filter ℝ} {node limit : M}

private theorem ext_curve {a b : HalfTrajectory X s hzero endFilter node limit}
    (h : a.curve = b.curve) : a = b := by
  cases a
  cases b
  cases h
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} (hX : IsAdaptedPseudoGradient f X)

/-- The complete flow restricted to the ray gives a half-trajectory with the chosen limit. -/
def ofFlow (hRay : s ∈ endFilter)
    (hlimit : Tendsto (fun t ↦ hX.flow t node) endFilter (𝓝 limit)) :
    HalfTrajectory X s hzero endFilter node limit where
  curve t := hX.flow t.val node
  nodeValue := hX.flow.map_zero_apply node
  integralCurve := (hX.isMIntegralCurve_flow node).isMIntegralCurveOn s |>.congr
    (fun _ ht ↦ extendCurve_apply _ _ ht)
  endLimit := hlimit.congr' (mem_of_superset hRay (by
    intro t ht
    exact (extendCurve_apply hzero (fun r : s ↦ hX.flow r.val node) ht).symm))

variable (hConnected : IsPreconnected s)

include hConnected in
/-- Endpoint uniqueness identifies every solution on the closed ray with the complete flow
from its actual node. -/
theorem eqOn_flow (a : HalfTrajectory X s hzero endFilter node limit) :
    EqOn (extendCurve hzero a.curve) (fun t ↦ hX.flow t node) s := by
  apply a.integralCurve.eqOn_of_isPreconnected
    ((hX.isMIntegralCurve_flow node).isMIntegralCurveOn s) hConnected hzero
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (hX.contMDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffAt)
  exact (extendCurve_apply hzero _ hzero).trans (a.nodeValue.trans
    (hX.flow.map_zero_apply node).symm)

include hX hConnected in
/-- At a fixed node the entire half-edge, as a map on its ray, is unique. -/
theorem eq_of_same_node (a b : HalfTrajectory X s hzero endFilter node limit) : a = b := by
  refine ext_curve (funext fun t ↦ ?_)
  have ha := eqOn_flow hX hConnected a t.property
  have hb := eqOn_flow hX hConnected b t.property
  simpa only [extendCurve_apply _ _ t.property] using ha.trans hb.symm

include hConnected in
/-- A half-edge proves convergence of the complete orbit from its node in the same direction. -/
theorem flow_tendsto (a : HalfTrajectory X s hzero endFilter node limit)
    (hRay : s ∈ endFilter) : Tendsto (fun t ↦ hX.flow t node) endFilter (𝓝 limit) :=
  a.endLimit.congr' (mem_of_superset hRay fun _ ht ↦ eqOn_flow hX hConnected a ht)

end HalfTrajectory

/-- An edge on nonnegative times, with the node at time zero. -/
abbrev ForwardEdge (X : (p : M) → TangentSpace 𝓘(ℝ, E) p) (node limit : M) :=
  HalfTrajectory X (Ici 0) (le_refl 0) atTop node limit

/-- An edge on nonpositive times, with the node at time zero. -/
abbrev BackwardEdge (X : (p : M) → TangentSpace 𝓘(ℝ, E) p) (node limit : M) :=
  HalfTrajectory X (Iic 0) (le_refl 0) atBot node limit

end HalfTrajectories

abbrev ProjectiveDiffeomorph :=
  ℙ ℝ (Fin 4 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ ℙ ℝ (Fin 4 → ℝ)

/-- Pull a fixed projective input Morse function back to the actual trine. -/
@[expose] def cupInputFunction (d : ProjectiveDiffeomorph) : TrineLevel → ℝ :=
  (rp3Function ∘ d) ∘ trineShearCoordinates

/-- The corresponding actual trine field. -/
@[expose] def cupInputField (d : ProjectiveDiffeomorph) (p : TrineLevel) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p :=
  VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
    trineShearCoordinates (Cup.inputField d) p

theorem cupInputField_adapted (d : ProjectiveDiffeomorph) :
    IsAdaptedPseudoGradient (cupInputFunction d) (cupInputField d) :=
  adapted_mpullback (Cup.inputField_adapted d) trineShearCoordinates

/-- The actual input field is a negative gradient for a smooth metric on the actual trine. -/
theorem cupInputField_exists_metric (d : ProjectiveDiffeomorph) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
        (fun p : TrineLevel ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p),
      letI : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :=
        ⟨g.toRiemannianMetric⟩
      ∀ p, -Manifold.mgradient 𝓘(ℝ, Fin 3 → ℝ) (cupInputFunction d) p = cupInputField d p :=
  IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq
    (isMorse_comp_models (isMorse_comp_models rp3_isMorse d) trineShearCoordinates).contMDiff
    (cupInputField_adapted d)

/-- The actual trine critical point carrying the input label `k` in the model `d`. -/
@[expose] def cupInputPoint (d : ProjectiveDiffeomorph) (k : Fin 4) : TrineLevel :=
  trineShearCoordinates.symm (d.symm (coordinateLine k))

/-- Each actual input label is its Morse index in that input's own function. -/
theorem cupInputPoint_index (d : ProjectiveDiffeomorph) (k : Fin 4) :
    manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) (cupInputFunction d) (cupInputPoint d k) = k := by
  let e := trineShearCoordinates.trans d
  have he : e (cupInputPoint d k) = coordinateLine k := by
    change d (trineShearCoordinates (trineShearCoordinates.symm (d.symm (coordinateLine k)))) = _
    rw [trineShearCoordinates.apply_symm_apply, d.apply_symm_apply]
  have hi := index_comp e (p := cupInputPoint d k) (rp3_isMorse.contMDiff.of_le (by simp) _)
    (by rw [he]; exact rp3_coordinateLine_critical k)
  rw [he] at hi
  exact hi.trans (rp3_index k)

private theorem cupInput_stable_iff (d : ProjectiveDiffeomorph) (k : Fin 4) (p : TrineLevel) :
    p ∈ (cupInputField_adapted d).flow.stableSet (cupInputPoint d k) ↔
      trineShearCoordinates p ∈ (Cup.inputField_adapted d).flow.stableSet
        (d.symm (coordinateLine k)) := by
  have h := preimage_stable (cupInputField_adapted d) (Cup.inputField_adapted d)
    trineShearCoordinates (trineShearCoordinates.mfderiv_apply_mpullback (by simp)
      (Cup.inputField d)) (cupInputPoint d k)
  rw [← h]
  simp only [mem_preimage, cupInputPoint, trineShearCoordinates.apply_symm_apply]

private theorem cupOutput_unstable_iff (k : Fin 4) (p : TrineLevel) :
    p ∈ trineShearMorseField_adapted.flow.unstableSet (trineShearMorsePoint k) ↔
      trineShearCoordinates p ∈ rp3SymmetricField_adapted.flow.unstableSet (coordinateLine k) := by
  have hTrine := preimage_unstable trineShearMorseField_adapted Incidence.shearField_adapted
    projectiveTrineDiffeomorph.symm
    (projectiveTrineDiffeomorph.symm.mfderiv_apply_mpullback (by simp) Incidence.shearField)
    (trineShearMorsePoint k)
  have hShear := preimage_unstable Incidence.shearField_adapted rp3SymmetricField_adapted
    Incidence.shearDiffeomorph
    (Incidence.shearDiffeomorph.mfderiv_apply_mpullback (by simp) rp3SymmetricField)
    (Incidence.shearDiffeomorph.symm (coordinateLine k))
  rw [← hTrine]
  simp only [trineShearMorsePoint, projectiveTrineDiffeomorph.symm_apply_apply, mem_preimage]
  rw [← hShear]
  simp only [mem_preimage, Incidence.shearDiffeomorph.apply_symm_apply, trineShearCoordinates]
  rfl

/-- A pure-flow Y-configuration with independently parametrized half-lines meeting at the
constant disc. The incident marks are the fixed three marks of the central disc, so the
endpoint of each half-line is at time zero. -/
structure YTree (i j z : Fin 4) where
  node : TrineLevel
  first : ForwardEdge (cupInputField Cup.valueDiffeomorph) node
    (cupInputPoint Cup.valueDiffeomorph i)
  second : ForwardEdge (cupInputField Cup.reverseValueDiffeomorph) node
    (cupInputPoint Cup.reverseValueDiffeomorph j)
  output : BackwardEdge trineShearMorseField node (trineShearMorsePoint z)

/-- The actual central holomorphic disc with all three evaluations at the common node. -/
@[expose] def YTree.centerDisc {i j z : Fin 4} (y : YTree i j z) :
    HolomorphicDisc triangleModel triangle triangleProductStructure := by
  refine ⟨⟨fun _ ↦ y.node.val, contMDiffOn_const, fun _ _ ↦ y.node.property⟩, ?_⟩
  intro w hw
  change mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ y.node.val) w Complex.I =
    triangleProductStructure y.node.val
      (mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ y.node.val) w (1 : ℂ))
  simp

/-- Every marked evaluation of this constant central map is the node. -/
theorem YTree.centerDisc_eval {i j z : Fin 4} (y : YTree i j z) (b : discBoundary) :
    (y.centerDisc.val.eval b).val = y.node.val := rfl

theorem YTree.centerDisc_not_nonconstant {i j z : Fin 4} (y : YTree i j z) :
    ¬ y.centerDisc.val.Nonconstant := by
  rintro ⟨_, _, h⟩
  exact h rfl

/-- Any constant central disc with that node is this disc on its entire geometric domain. -/
theorem YTree.centerDisc_eqOn {i j z : Fin 4} (y : YTree i j z)
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hu : ¬ u.val.Nonconstant) (b : discBoundary) (hb : (u.val.eval b).val = y.node.val) :
    EqOn (u.val : ℂ → TrineProduct) (y.centerDisc.val : ℂ → TrineProduct) closedDisc := by
  have hb' : (b : ℂ) ∈ closedDisc := Metric.sphere_subset_closedBall b.property
  intro w hw
  have he : u.val w = u.val b := Classical.not_not.mp fun hn ↦ hu ⟨⟨w, hw⟩, ⟨b, hb'⟩, hn⟩
  exact he.trans hb

/-- Evaluation of the central disc gives the whole actual three-field fibre in `eCup`. -/
def yTreeEquivFlowFibre (i j z : Fin 4) : YTree i j z ≃ Cup.FlowFibre i j z := by
  let toFlowFibre (y : YTree i j z) : Cup.FlowFibre i j z := by
    refine ⟨trineShearCoordinates y.node,
      (cupInput_stable_iff Cup.valueDiffeomorph i y.node).1 ?_,
      (cupInput_stable_iff Cup.reverseValueDiffeomorph j y.node).1 ?_,
      (cupOutput_unstable_iff z y.node).1 ?_⟩
    · exact Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto (cupInputField_adapted _)
        isPreconnected_Ici y.first (Ici_mem_atTop 0))
    · exact Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto (cupInputField_adapted _)
        isPreconnected_Ici y.second (Ici_mem_atTop 0))
    · exact Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
        isPreconnected_Iic y.output (Iic_mem_atBot 0))
  let fromFlowFibre (p : Cup.FlowFibre i j z) : YTree i j z := by
    let q := trineShearCoordinates.symm p.val
    have hq : Cup.FlowNode i j z (trineShearCoordinates q) := by
      simpa only [q, trineShearCoordinates.apply_symm_apply] using p.property
    exact ⟨q, HalfTrajectory.ofFlow (cupInputField_adapted _) (Ici_mem_atTop 0)
      (Flow.mem_stableSet.1 ((cupInput_stable_iff Cup.valueDiffeomorph i q).2 hq.1)),
      HalfTrajectory.ofFlow (cupInputField_adapted _) (Ici_mem_atTop 0)
        (Flow.mem_stableSet.1 ((cupInput_stable_iff Cup.reverseValueDiffeomorph j q).2 hq.2.1)),
      HalfTrajectory.ofFlow trineShearMorseField_adapted (Iic_mem_atBot 0)
        (Flow.mem_unstableSet.1 ((cupOutput_unstable_iff z q).2 hq.2.2))⟩
  have hinj : Injective toFlowFibre := by
    intro a b hab
    have h := trineShearCoordinates.injective (congrArg Subtype.val hab)
    obtain ⟨p, a₁, a₂, a₃⟩ := a
    obtain ⟨q, b₁, b₂, b₃⟩ := b
    change p = q at h
    subst q
    rw [HalfTrajectory.eq_of_same_node (cupInputField_adapted _) isPreconnected_Ici a₁ b₁,
      HalfTrajectory.eq_of_same_node (cupInputField_adapted _) isPreconnected_Ici a₂ b₂,
      HalfTrajectory.eq_of_same_node trineShearMorseField_adapted isPreconnected_Iic a₃ b₃]
  have hright (p : Cup.FlowFibre i j z) : toFlowFibre (fromFlowFibre p) = p :=
    Subtype.ext (trineShearCoordinates.apply_symm_apply p.val)
  exact ⟨toFlowFibre, fromFlowFibre, fun y ↦ hinj (hright (toFlowFibre y)), hright⟩

/-- Every degree-compatible actual Y-tree fibre has exactly one configuration. -/
theorem card_yTree (i j z : Fin 4) (h : i.val + j.val = z.val) : Nat.card (YTree i j z) = 1 :=
  (Nat.card_congr (yTreeEquivFlowFibre i j z)).trans (Cup.card_flowFibre i j z h)

abbrev TrineDisc := HolomorphicDisc triangleModel triangle triangleProductStructure

open Pearl

/-- The selected class-zero unary and binary rigid fibres. The other arities belong to a
separate part of a full pearl presentation. -/
@[expose] def pureLowArityFamily : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology where
  moduli
    | 1, x, z => Subtype fun _ : Unary (x 0) z ↦ (x 0).val + 1 = z.val
    | 2, x, z => Subtype fun _ : YTree (x 0) (x 1) z ↦ (x 0).val + (x 1).val = z.val
    | _, _, _ => Empty
  relClass _ _ _ _ := 0

/-- The unary carrier contains no discs. The binary carrier contains the actual constant disc. -/
@[expose] def pureLowArityDiscs : ∀ n x z, pureLowArityFamily.moduli n x z → List TrineDisc
  | 0, _, _, c => Empty.elim c
  | 1, _, _, _ => []
  | 2, _, _, c => [c.val.centerDisc]
  | _ + 3, _, _, c => Empty.elim c

private theorem pureLowArityDiscs_filtered (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (c : pureLowArityFamily.moduli n x z) :
    nonconstantTriangleDiscs (pureLowArityDiscs n x z c) = [] := by
  rcases n with _ | _ | _ | n
  · exact Empty.elim c
  · simp [pureLowArityDiscs, nonconstantTriangleDiscs]
  · simp [pureLowArityDiscs, nonconstantTriangleDiscs, c.val.centerDisc_not_nonconstant]
  · exact Empty.elim c

/-- The zero label is the full relative class of the actual component list. -/
theorem pureLowArityFamily_discClassAccounting :
    OperationFamily.DiscClassAccounting pureLowArityFamily pureLowArityDiscs := by
  intro n x z c
  change 0 = _
  rw [← nonconstantTriangleDiscs_sum_class, pureLowArityDiscs_filtered]
  simp

/-- The full rigid unary pure-flow fibre of the selected family. -/
def pureLowArityUnaryEquivSlice (i z : Fin 4) (h : i.val + 1 = z.val) :
    pureLowArityFamily.moduli 1 ![i] z ≃ trineShearMorseField_adapted.morseTrajectorySlice
      (trineShearMorsePoint z) (trineShearMorsePoint i) := by
  change {u : Unary i z // i.val + 1 = z.val} ≃ _
  exact (Equiv.subtypeUnivEquiv fun _ ↦ h).trans (unaryEquivSlice i z h)

/-- The full rigid binary pure-flow fibre of the selected family. -/
def pureLowArityBinaryEquivFlowFibre (i j z : Fin 4) (h : i.val + j.val = z.val) :
    pureLowArityFamily.moduli 2 ![i, j] z ≃ Cup.FlowFibre i j z := by
  change {u : YTree i j z // i.val + j.val = z.val} ≃ _
  exact (Equiv.subtypeUnivEquiv fun _ ↦ h).trans (yTreeEquivFlowFibre i j z)

/-- Every selected rigid fibre is finite, by the exhaustive geometric equivalences. -/
theorem pureLowArityFamily_finite : pureLowArityFamily.FiniteFibres := by
  intro n x z
  rcases n with _ | _ | _ | n
  · exact inferInstanceAs (Finite Empty)
  · change Finite {u : Unary (x 0) z // (x 0).val + 1 = z.val}
    by_cases h : (x 0).val + 1 = z.val
    · let : Finite (Unary (x 0) z) := Finite.of_equiv Bool (unaryEquivBool (x 0) z h).symm
      infer_instance
    · let : IsEmpty {u : Unary (x 0) z // (x 0).val + 1 = z.val} := ⟨fun u ↦ h u.property⟩
      infer_instance
  · change Finite {u : YTree (x 0) (x 1) z // (x 0).val + (x 1).val = z.val}
    by_cases h : (x 0).val + (x 1).val = z.val
    · let := Cup.flowFibreUnique (x 0) (x 1) z h
      let : Finite (YTree (x 0) (x 1) z) :=
        Finite.of_equiv _ (yTreeEquivFlowFibre (x 0) (x 1) z).symm
      infer_instance
    · let : IsEmpty {u : YTree (x 0) (x 1) z // (x 0).val + (x 1).val = z.val} :=
        ⟨fun u ↦ h u.property⟩
      infer_instance
  · exact inferInstanceAs (Finite Empty)

/-- The zero-dimensional degree equations and zero relative class give the rigid index. -/
theorem pureLowArityFamily_rigidIndex :
    pureLowArityFamily.RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom := by
  intro n x z c
  rcases n with _ | _ | _ | n
  · exact Empty.elim c
  · have h : (x 0).val + 1 = z.val := c.property
    refine ⟨by simp [pureLowArityFamily], ?_, by simp⟩
    change (z.val : ℤ) + trineRelativeMaslov.hom.toAddMonoidHom 0 =
      (∑ j : Fin 1, ((x j).val : ℤ)) + 2 - 1
    rw [map_zero, add_zero, Fin.sum_univ_one]
    omega
  · have h : (x 0).val + (x 1).val = z.val := c.property
    refine ⟨by simp [pureLowArityFamily], ?_, by simp⟩
    change (z.val : ℤ) + trineRelativeMaslov.hom.toAddMonoidHom 0 =
      (∑ j : Fin 2, ((x j).val : ℤ)) + 2 - 2
    rw [map_zero, add_zero, Fin.sum_univ_two]
    omega
  · exact Empty.elim c

/-- The selected pure-flow unary counts give the zero Morse differential. -/
theorem pureLowArityFamily_morseParity :
    TrineMorseParity pureLowArityFamily pureLowArityFamily_finite := by
  refine trineMorseParity_of_projectiveSlices pureLowArityFamily pureLowArityFamily_finite
    triangleProductStructure_tames pureLowArityDiscs pureLowArityFamily_discClassAccounting
    pureLowArityFamily_rigidIndex rp3SymmetricField_adapted rp3SymmetricField_reflection ?_
  intro i z h
  exact (Equiv.subtypeUnivEquiv (pureLowArityDiscs_filtered 1 ![i] z)).trans
    ((pureLowArityUnaryEquivSlice i z h).trans (trineShearMorseSliceEquiv i z))

/-- The selected class-zero Y counts are the cup coefficients in the checked trine basis. -/
theorem pureLowArityFamily_cupAtZeroClass :
    TrineCupAtZeroClass pureLowArityFamily pureLowArityFamily_finite
      (trineCohomologyBasis (k := K)) := by
  refine OperationFamily.trineCupAtZeroClass_of_flowFibres pureLowArityFamily
    pureLowArityFamily_finite triangleProductStructure_tames pureLowArityDiscs
    pureLowArityFamily_discClassAccounting ?_
  intro i j z h
  exact (Equiv.subtypeUnivEquiv (pureLowArityDiscs_filtered 2 ![i, j] z)).trans
    (pureLowArityBinaryEquivFlowFibre i j z h)

/-- Insert the constructed pure-flow branches in a presentation of the remaining configurations.
In arities one and two we retain exactly the configurations with a nonconstant disc component. -/
@[expose] def withPureLowArity (other : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (discs : ∀ n x z, other.moduli n x z → List TrineDisc) :
    OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology where
  moduli n x z := pureLowArityFamily.moduli n x z ⊕
    {c : other.moduli n x z // (n = 1 ∨ n = 2) → nonconstantTriangleDiscs (discs n x z c) ≠ []}
  relClass n x z := Sum.elim (pureLowArityFamily.relClass n x z) (fun c ↦ other.relClass n x z c.val)

/-- The component list retains the actual discs of either branch. -/
@[expose] def withPureLowArityDiscs
    (other : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (discs : ∀ n x z, other.moduli n x z → List TrineDisc) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) :
    (withPureLowArity other discs).moduli n x z → List TrineDisc :=
  Sum.elim (pureLowArityDiscs n x z) (fun c ↦ discs n x z c.val)

/-- Class accounting passes to the selected family from the explicitly supplied complement. -/
theorem withPureLowArity_discClassAccounting
    (other : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (discs : ∀ n x z, other.moduli n x z → List TrineDisc)
    (h : OperationFamily.DiscClassAccounting other discs) :
    OperationFamily.DiscClassAccounting (withPureLowArity other discs)
      (withPureLowArityDiscs other discs) := by
  intro n x z c
  cases c with
  | inl a => exact pureLowArityFamily_discClassAccounting n x z a
  | inr b => exact h n x z b.val

/-- Finiteness of the supplied complement extends to the selected family. -/
theorem withPureLowArity_finite
    (other : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (discs : ∀ n x z, other.moduli n x z → List TrineDisc) (h : other.FiniteFibres) :
    (withPureLowArity other discs).FiniteFibres := by
  intro n x z
  let := pureLowArityFamily_finite n x z
  let := h n x z
  change Finite (_ ⊕ {c : other.moduli n x z // _})
  infer_instance

/-- The rigid-index identity on the complement extends to the selected family. -/
theorem withPureLowArity_rigidIndex
    (other : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (discs : ∀ n x z, other.moduli n x z → List TrineDisc)
    (h : other.RigidIndex FloerCountData.trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom) :
    (withPureLowArity other discs).RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom := by
  intro n x z c
  cases c with
  | inl a => exact pureLowArityFamily_rigidIndex n x z a
  | inr b => exact h n x z b.val

private def filteredDiscEquivPure
    (other : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (discs : ∀ n x z, other.moduli n x z → List TrineDisc) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (harity : n = 1 ∨ n = 2) :
    {c : (withPureLowArity other discs).moduli n x z //
      nonconstantTriangleDiscs (withPureLowArityDiscs other discs n x z c) = []} ≃
      pureLowArityFamily.moduli n x z where
  toFun
    | ⟨.inl a, _⟩ => a
    | ⟨.inr b, h⟩ => (b.property harity h).elim
  invFun a := ⟨.inl a, pureLowArityDiscs_filtered n x z a⟩
  left_inv := by
    rintro ⟨a | b, h⟩
    · rfl
    · exact (b.property harity h).elim
  right_inv _ := rfl

/-- `eMorse` for the selected family. The remaining unary configurations have discs. -/
def withPureLowArity_eMorse
    (other : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (discs : ∀ n x z, other.moduli n x z → List TrineDisc) (i z : Fin 4) (h : i.val + 1 = z.val) :
    {c : (withPureLowArity other discs).moduli 1 ![i] z //
      nonconstantTriangleDiscs (withPureLowArityDiscs other discs 1 ![i] z c) = []} ≃
      trineShearMorseField_adapted.morseTrajectorySlice
        (trineShearMorsePoint z) (trineShearMorsePoint i) :=
  (filteredDiscEquivPure other discs 1 ![i] z (Or.inl rfl)).trans (pureLowArityUnaryEquivSlice i z h)

/-- `eCup` for the selected family. The remaining binary configurations have discs. -/
def withPureLowArity_eCup
    (other : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (discs : ∀ n x z, other.moduli n x z → List TrineDisc)
    (i j z : Fin 4) (h : i.val + j.val = z.val) :
    {c : (withPureLowArity other discs).moduli 2 ![i, j] z //
      nonconstantTriangleDiscs (withPureLowArityDiscs other discs 2 ![i, j] z c) = []} ≃
      Cup.FlowFibre i j z :=
  (filteredDiscEquivPure other discs 2 ![i, j] z (Or.inr rfl)).trans
    (pureLowArityBinaryEquivFlowFibre i j z h)

end JainFirst.PaperFaithful.Pearl2.MorseCarriers
