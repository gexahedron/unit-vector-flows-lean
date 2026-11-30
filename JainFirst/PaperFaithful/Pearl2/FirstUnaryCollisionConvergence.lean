module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionAnalysis
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSphereGauge
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryNativeConvergence
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.Floer.StableDiscs

/-!
# Literal two-marked Gromov convergence at a unary collision

The native rooted tree, smooth-locus convergence, nodal collapse and exact
class are the original data. The mark condition is imposed on both ordered
exterior markings, so the constant component is genuinely stable.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary FirstUnaryBoundaryTree
open TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineShearMorseField_adapted.flow
local notation "DiscSource" => ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc)

/-- Gromov convergence of the two actual ordered markings to a stable two-marked tree. -/
def TwoMarkedDiscGromovConverges (u : ℕ → Disc triangleModel triangle)
    (mark : ℕ → Fin 2 → discBoundary) (v : TwoMarkedStableDisc) : Prop :=
  let T := v.tree
  let collapsesAt (r : ℕ → OnePoint ℂ → OnePoint ℂ) (p q : OnePoint ℂ) :=
    ∀ S : Set (OnePoint ℂ), IsCompact S → S ⊆ {p}ᶜ →
      ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, MapsTo (r n) S U
  ∃ r : Fin (T.nodes + 1) → ℕ → SphereAutomorphism,
    (∀ i, (T.component i).boundary.Nonempty → ∀ n, (r i n) '' DiscSource = DiscSource) ∧
    (∀ i (S : Set ℂ), IsCompact S → S ⊆ T.smoothLocus i →
      ∀ᶠ n in atTop, ∀ z ∈ S, (r i n) (z : OnePoint ℂ) ∈ DiscSource) ∧
    (∀ i, let f : ℕ → ℂ → TrineProduct := fun n z ↦ u n (((r i n) (z : OnePoint ℂ)).elim 0 id)
      let g := fun z : ℂ ↦ (T.component i).toFun (z : OnePoint ℂ)
      TendstoLocallyUniformlyOn f g atTop (T.smoothLocus i) ∧
      ∀ x (S : Set ℂ), IsCompact S →
        S ⊆ T.smoothLocus i ∩ g ⁻¹' (extChartAt triangleModel x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt triangleModel x ∘ f n) (T.smoothLocus i))
          (iteratedFDerivWithin ℝ k (extChartAt triangleModel x ∘ g) (T.smoothLocus i)) atTop S) ∧
    (∀ j, collapsesAt (fun n ↦ (r (T.parent j) n).symm ∘ (r j.succ n))
        (T.flag (.inr j)) (T.flag (.inl j)) ∧
      collapsesAt (fun n ↦ (r j.succ n).symm ∘ (r (T.parent j) n))
        (T.flag (.inl j)) (T.flag (.inr j))) ∧
    Tendsto (fun n ↦ (r T.markedVertex n).symm ((mark n 0 : ℂ) : OnePoint ℂ))
      atTop (𝓝 T.mark.val) ∧
    Tendsto (fun n ↦ (r v.secondVertex n).symm ((mark n 1 : ℂ) : OnePoint ℂ))
      atTop (𝓝 v.secondMark.val) ∧
    Tendsto (fun n ↦ (u n).area trineProductForm) atTop (𝓝 (T.energy trineProductForm)) ∧
    (∀ᶠ n in atTop, (u n).relClass = T.relClass)

private theorem flag_at_one (i : Fin 3) (upper : Bool) (e : EdgeFlag 1) :
    (collisionFlag i upper e : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  cases e with
  | inl j =>
    have h : rootMark upper (nodeSlot upper).succ = triangleFirstMark := by cases upper <;> rfl
    change ((rootMark upper (nodeSlot upper).succ : ℂ) : OnePoint ℂ) = _
    rw [h, firstMark_value]
  | inr j =>
    have he : j = 0 := Subsingleton.elim _ _
    subst j
    change ((triangleFirstMark : ℂ) : OnePoint ℂ) = _
    rw [firstMark_value]

private theorem component_source (i : Fin 3) (v : Fin 2) : (component i v).source = DiscSource := by
  fin_cases v <;> rfl

private theorem smoothLocus_eq (i : Fin 3) (upper : Bool) (v : Fin 2) :
    (nativeTree i upper).smoothLocus v = puncturedClosedDisc := by
  ext z
  change ((z : OnePoint ℂ) ∈ (component i v).source ∧
    ∀ e : EdgeFlag 1, edgeVertex (fun _ ↦ 0) e = v →
      (z : OnePoint ℂ) ≠ (collisionFlag i upper e : OnePoint ℂ)) ↔ _
  rw [component_source]
  constructor
  · rintro ⟨⟨y, hy, he⟩, hn⟩
    have hz : z ∈ closedDisc := OnePoint.coe_injective he ▸ hy
    refine ⟨hz, fun heq ↦ ?_⟩
    have hf (e : EdgeFlag 1) : (z : OnePoint ℂ) = (collisionFlag i upper e : OnePoint ℂ) :=
      (congrArg ((↑) : ℂ → OnePoint ℂ) heq).trans (flag_at_one i upper e).symm
    fin_cases v
    · exact hn (.inl 0) rfl (hf _)
    · exact hn (.inr 0) rfl (hf _)
  · rintro ⟨hz, hn⟩
    refine ⟨⟨z, hz, rfl⟩, fun e _ he ↦ ?_⟩
    exact hn (OnePoint.coe_injective (he.trans (flag_at_one i upper e)))

private def gauges (v : Fin 2) (n : ℕ) : SphereAutomorphism :=
  Fin.cases (collisionSphereGauge n) (fun _ ↦ Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) v

private theorem gauges_disc (v : Fin 2) (n : ℕ) : (gauges v n) '' DiscSource = DiscSource := by
  fin_cases v
  · exact collisionSphereGauge_image_disc n
  · exact Set.image_id _

private theorem first_phase_mark (i : Fin 3) (w : MinimumPhase) :
    ((fromPhase i w).disc.mark 0 : ℂ) = 1 := firstMark_value

private theorem phase_map_eq (i : Fin 3) (w : MinimumPhase) :
    (fromPhase i w).disc.map = (normalizedRaw i).disc.map := by
  unfold fromPhase phaseDisc triangleTwoMarkedDisc normalizedRaw TriangleNullaryCarrier.Raw.attach
  rfl

private theorem root_mark_val (i : Fin 3) (upper : Bool) :
    (target i upper).tree.mark.val = ((-1 : ℂ) : OnePoint ℂ) := by
  cases upper <;> rfl

private theorem second_mark_val (i : Fin 3) (upper : Bool) :
    (target i upper).secondMark.val = ((ghostInputPosition upper : ℂ) : OnePoint ℂ) := by
  cases upper <;> rfl

private theorem root_gauge_inv_on_disc (n : ℕ) {z : ℂ} (hz : z ∈ closedDisc) :
    (gauges 0 n).symm (z : OnePoint ℂ) = ((collisionGauge n).invFun z : OnePoint ℂ) := by
  change (collisionSphereGauge n).symm (z : OnePoint ℂ) = _
  rw [collisionSphereGauge_inv, collisionSphereGauge_disc n hz, collisionGauge_inv]

/-- The two actual approaching families have the literal stable ghost limit.
The root and leaf guards retain their source maps, both ordered marks, the
whole sphere neck collapse, all within derivatives, and the integral class. -/
theorem actual_collision_gromov_limit (i : Fin 3) (upper : Bool) :
    TwoMarkedDiscGromovConverges
      (fun n ↦ (fromPhase i (collisionPhase upper n)).disc.map.val)
      (fun n j ↦ (fromPhase i (collisionPhase upper n)).disc.mark j) (target i upper) := by
  refine ⟨gauges, fun v _ n ↦ gauges_disc v n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v S _ hS
    rw [show (target i upper).tree.smoothLocus v = puncturedClosedDisc from smoothLocus_eq i upper v] at hS
    exact Eventually.of_forall (fun n z hz ↦ by
      rw [← gauges_disc v n]
      exact ⟨(z : OnePoint ℂ), ⟨z, (hS hz).1, rfl⟩, rfl⟩)
  · intro v
    change Fin 2 at v
    rw [show (target i upper).tree.smoothLocus v = puncturedClosedDisc from smoothLocus_eq i upper v]
    fin_cases v
    · have he (n : ℕ) : EqOn (fun z : ℂ ↦ (fromPhase i (collisionPhase upper n)).disc.map.val
          (((gauges (0 : Fin 2) n) (z : OnePoint ℂ)).elim 0 id))
          (fun z ↦ (fromPhase i (collisionPhase upper n)).disc.map.val ((collisionGauge n).toFun z))
          puncturedClosedDisc := by
        intro z hz
        change (fromPhase i (collisionPhase upper n)).disc.map.val
          ((collisionSphereGauge n (z : OnePoint ℂ)).elim 0 id) = _
        rw [collisionSphereGauge_disc n hz.1]
        rfl
      refine ⟨(collision_maps_tendstoLocallyUniformlyOn i upper).congr (fun n ↦ (he n).symm), ?_⟩
      intro x S hcompact hS k
      have hc (n : ℕ) : EqOn (fun z ↦ extChartAt triangleModel x
          ((fromPhase i (collisionPhase upper n)).disc.map.val ((collisionGauge n).toFun z)))
          (fun z ↦ extChartAt triangleModel x ((fromPhase i (collisionPhase upper n)).disc.map.val
            (((gauges (0 : Fin 2) n) (z : OnePoint ℂ)).elim 0 id))) puncturedClosedDisc :=
        fun _ hz ↦ congrArg (extChartAt triangleModel x) ((he n hz).symm)
      exact (collision_derivatives_tendstoUniformlyOn i upper x S hcompact hS k).congr
        (Eventually.of_forall fun n _ hz ↦
          ((hc n).iteratedFDerivWithin k) (hS hz).1)
    · constructor
      · apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
        apply FirstUnaryNativeConvergence.tendstoUniformlyOn_of_eqOn
        intro n z _
        change (fromPhase i (collisionPhase upper n)).disc.map.val z = (normalizedRaw i).disc.map.val z
        rw [phase_map_eq]
      · intro x S _ _ k
        apply FirstUnaryNativeConvergence.tendstoUniformlyOn_of_eqOn
        intro n z _
        have hmap : (fun t : ℂ ↦ (fromPhase i (collisionPhase upper n)).disc.map.val t) =
            (fun t : ℂ ↦ (normalizedRaw i).disc.map.val t) := by
          funext t
          rw [phase_map_eq]
        change iteratedFDerivWithin ℝ k (extChartAt triangleModel x ∘
          (fun t : ℂ ↦ (fromPhase i (collisionPhase upper n)).disc.map.val t)) puncturedClosedDisc z =
          iteratedFDerivWithin ℝ k (extChartAt triangleModel x ∘
            (fun t : ℂ ↦ (normalizedRaw i).disc.map.val t)) puncturedClosedDisc z
        rw [hmap]
  · intro j
    change Fin 1 at j
    have h₁ : ((target i upper).tree.flag (.inl j) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      flag_at_one i upper (.inl j)
    have h₂ : ((target i upper).tree.flag (.inr j) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      flag_at_one i upper (.inr j)
    rw [h₁, h₂]
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    constructor <;> intro S hS havoid U hU
    · change ∀ᶠ n : ℕ in atTop, MapsTo (fun z ↦ (collisionSphereGauge n).symm z) S U
      exact (collisionSphereGauge_collapses S hS havoid U hU).mono (fun n hn z hz ↦ by
        change (collisionSphereGauge n).symm z ∈ U
        exact (collisionSphereGauge_inv n z).symm ▸ hn hz)
    · exact collisionSphereGauge_collapses S hS havoid U hU
  · rw [root_mark_val]
    apply tendsto_const_nhds.congr
    intro n
    change ((-1 : ℂ) : OnePoint ℂ) = (gauges (0 : Fin 2) n).symm
      (((fromPhase i (collisionPhase upper n)).disc.mark 0 : ℂ) : OnePoint ℂ)
    rw [first_phase_mark, root_gauge_inv_on_disc n (show (1 : ℂ) ∈ closedDisc from by simp)]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (collisionPhase_pullback_marks upper n).1.symm
  · rw [second_mark_val]
    apply tendsto_const_nhds.congr
    intro n
    change ((ghostInputPosition upper : ℂ) : OnePoint ℂ) =
      (gauges 0 n).symm (((phaseDisc i (collisionPhase upper n).val
        (collisionPhase upper n).property.1).mark 1 : ℂ) : OnePoint ℂ)
    rw [phaseDisc_mark_one, root_gauge_inv_on_disc n
      (sphere_subset_closedBall (collisionPhase upper n).val.property)]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (collisionPhase_pullback_marks upper n).2.symm
  · apply tendsto_const_nhds.congr
    intro n
    rw [target_energy_eq, j0R4_triangleDisc_area_eq_relativeArea,
      (fromPhase i (collisionPhase upper n)).disc.class_eq]
  · exact Eventually.of_forall (fun n ↦ ((fromPhase i (collisionPhase upper n)).disc.class_eq).trans
      (target_relClass i upper).symm)

/-- The actual forward half-rays converge in the compact-open topology to the
external ray of the same-field binary component. -/
theorem collision_forward_curves_compactOpen (i : Fin 3) (upper : Bool) :
    ∃ (u : ℕ → C(Ici (0 : ℝ), TrineLevel)) (v : C(Ici (0 : ℝ), TrineLevel)),
      (∀ n, ⇑(u n) = (fromPhase i (collisionPhase upper n)).input.curve) ∧
      ⇑v = (MinimumY.minimum.input (nodeSlot upper).rev).curve ∧ Tendsto u atTop (𝓝 v) := by
  let F : C(TrineLevel × Ici (0 : ℝ), TrineLevel) :=
    ⟨fun q ↦ Φ q.2.val q.1, (Φ).cont'.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩
  have hstart := (continuous_axialBoundary i).continuousAt.tendsto.comp (collisionPhase_tendsto upper)
  have hbase : Incidence.axialBoundary i (1 : Circle) = p₀ :=
    (Incidence.axialBoundary_one i).trans trineShearMorsePoint_zero.symm
  rw [hbase] at hstart
  refine ⟨fun n ↦ F.curry (Incidence.axialBoundary i (collisionPhase upper n).val), F.curry p₀,
    ?_, ?_, F.curry.continuous.continuousAt.tendsto.comp hstart⟩
  · intro n
    funext t
    exact (fromPhase_input_curve i (collisionPhase upper n) t).symm
  · funext t
    rfl

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
