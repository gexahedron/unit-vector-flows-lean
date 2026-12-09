module

public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Floer.GraphConstantDiscEndpointBranes
public import JainFirst.Floer.GraphDiscEndpointTangent
public import JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.GraphConstantDiscEndpointBranes
import all JainFirst.Floer.GraphDiscEndpointBranes
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.EquatorRelativeArea
import all JainFirst.TiltedTorusRotations

/-!
# Regrouped edge tangents are the original native stage tangents

Each edge has either its original antidiagonal sphere carrier or its two
original circle carriers. Their tangent witnesses assemble into the
literal `NativeStageCarrier`; the exact derivatives of `nativeStageParam`
identify the assembled velocity. This proves the equivalence at every
ambient point, without assuming membership in the support separately.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

local instance graphStageDiscEndpointSphereFinrank :
    Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)
local notation "C" => roundDiscEquatorEndpointBrane
local notation "A" => graphConstantDiscEndpointAntidiagonalBrane
local notation "Q" => graphDiscEndpointProductBrane C C

/-- The circle embedding used by the physical endpoint is the original
circle embedding in the native graph-stage brane. -/
theorem graphStageDiscEndpointEquatorEmbedding : (C).embedding = equatorBraneParam := by
  funext z
  change Circle at z
  change roundRiemannSphere ((z : ℂ) : OnePoint ℂ) =
    OnePoint.homeomorphSphere ((z : ℂ) : OnePoint ℂ)
  exact roundRiemannSphere_apply _

private theorem stageEndpointEquator_mdifferentiable :
    MDifferentiable (C).model (𝓡 2) (C).embedding :=
  fun y ↦ (contMDiff_roundDiscEquatorEndpointBrane y).mdifferentiableAt (by simp)

private theorem stageEndpointEquator_derivative_apply
    (y : Circle) (a : TangentSpace (𝓡 1) y) :
    (mfderiv (M := Circle) (𝓡 1) (𝓡 2) (C).embedding y a : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 1) (𝓡 2) equatorBraneParam y a :=
  congrArg (fun f : Circle → UnitSphere ↦
    (mfderiv (𝓡 1) (𝓡 2) f y a : EuclideanSpace ℝ (Fin 2)))
      graphStageDiscEndpointEquatorEmbedding

private theorem stageEndpointEquator_tangent_witness
    (x : UnitSphere) (v : TangentSpace (𝓡 2) x) (h : (C).TangentAt x v) :
    ∃ y : Circle, equatorBraneParam y = x ∧
      ∃ a : TangentSpace (𝓡 1) y, mfderiv (𝓡 1) (𝓡 2) equatorBraneParam y a = v := by
  obtain ⟨y, hy, w, hw, hwv⟩ := h
  change w = v at hwv
  change (C).embedding y = x at hy
  change w ∈ (mfderiv (M := Circle) (𝓡 1) (𝓡 2) (C).embedding y).range at hw
  obtain ⟨a, ha⟩ := hw
  exact ⟨y, (congrFun graphStageDiscEndpointEquatorEmbedding y).symm.trans hy,
    a, (stageEndpointEquator_derivative_apply y a).symm.trans (ha.trans hwv)⟩

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The original physical pair brane carried by a stage edge. -/
def graphStageDiscEndpointFactorBrane (s : Finset E) (e : E) :
    BraneData I₂ (UnitSphere × UnitSphere) := if e ∈ s then A else Q

omit [Fintype E] in
/-- Every literal edge-factor embedding is differentiable in its own
original intrinsic atlas. -/
theorem graphStageDiscEndpointFactorBrane_mdifferentiable (s : Finset E) (e : E) :
    MDifferentiable (graphStageDiscEndpointFactorBrane s e).model I₂
      (graphStageDiscEndpointFactorBrane s e).embedding := by
  let IsDiff (B : BraneData I₂ (UnitSphere × UnitSphere)) : Prop :=
    MDifferentiable B.model I₂ B.embedding
  change IsDiff (if e ∈ s then A else Q)
  by_cases he : e ∈ s
  · have hB : (if e ∈ s then A else Q) = A := ite_eq_left he
    exact Eq.mpr (congrArg IsDiff hB)
      (graphConstantDiscEndpointAntidiagonalBrane_isSmoothEmbedding.isImmersion.contMDiff.mdifferentiable
        (by simp))
  · have hB : (if e ∈ s then A else Q) = Q := ite_eq_right he
    exact Eq.mpr (congrArg IsDiff hB)
      (stageEndpointEquator_mdifferentiable.prodMap stageEndpointEquator_mdifferentiable)

local notation "Iₛ" => sphereProductModel (Dart E)

/-- The original stage tangent is exactly its coordinate edge tangents.
All preimages and velocities belong to the original native carriers. -/
theorem graphStageDiscEndpointBrane_tangentAt (s : Finset E)
    (x : Dart E → UnitSphere) (v : TangentSpace Iₛ x) :
    (nativeStageBrane s).TangentAt x v ↔
      ∀ e : E, (graphStageDiscEndpointFactorBrane s e).TangentAt
        (x (e, false), x (e, true)) (v (e, false), v (e, true)) := by
  constructor
  · rintro ⟨p, hp, w, hw, hwv⟩ e
    change w = v at hwv
    change w ∈ (mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p).range at hw
    obtain ⟨a, ha⟩ := hw
    have hv : mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p a = v := ha.trans hwv
    change nativeStageParam s p = x at hp
    by_cases he : e ∈ s
    · rw [graphStageDiscEndpointFactorBrane, ite_eq_left he]
      have hpoint : (p.1 ⟨e, he⟩, -p.1 ⟨e, he⟩) = (x (e, false), x (e, true)) := by
        simpa only [nativeStageParam, dite_eq_left he, Bool.false_eq_true, ite_false, ite_true]
          using congrArg (fun z : Dart E → UnitSphere ↦ (z (e, false), z (e, true))) hp
      have hderiv : mfderiv (𝓡 2) I₂ (fun z : UnitSphere ↦ (z, -z)) (p.1 ⟨e, he⟩)
          (a.1 ⟨e, he⟩) = (v (e, false), v (e, true)) :=
        (stage_mfderiv_antidiagonal s p a ⟨e, he⟩).symm.trans
          (congrArg (fun z ↦ (z (e, false), z (e, true))) hv)
      exact ⟨p.1 ⟨e, he⟩, hpoint, (v (e, false), v (e, true)),
        ⟨a.1 ⟨e, he⟩, hderiv⟩, rfl⟩
    · rw [graphStageDiscEndpointFactorBrane, ite_eq_right he]
      have hc (b : Bool) : (C).TangentAt (x (e, b)) (v (e, b)) := by
        let d : StageEquatorDart s := ⟨(e, b), he⟩
        have hpoint : (C).embedding (p.2 d) = x (e, b) := by
          apply (congrFun graphStageDiscEndpointEquatorEmbedding (p.2 d)).trans
          simpa only [nativeStageParam, dite_eq_right he, d] using congrFun hp (e, b)
        have hderiv : mfderiv (M := Circle) (𝓡 1) (𝓡 2) (C).embedding (p.2 d) (a.2 d) = v (e, b) :=
          (stageEndpointEquator_derivative_apply (p.2 d) (a.2 d)).trans
            ((stage_mfderiv_equator s p a d).symm.trans (congrFun hv (e, b)))
        exact ⟨p.2 d, hpoint, v (e, b), ⟨a.2 d, hderiv⟩, rfl⟩
      exact (graphDiscEndpointProductBrane_tangentAt C C stageEndpointEquator_mdifferentiable
        stageEndpointEquator_mdifferentiable _ _).2 ⟨hc false, hc true⟩
  · intro h
    have hA (e : (↑s : Type)) :
        ∃ y : UnitSphere, (y, -y) = (x (e.val, false), x (e.val, true)) ∧
          ∃ a : TangentSpace (𝓡 2) y,
            mfderiv (𝓡 2) I₂ (fun z : UnitSphere ↦ (z, -z)) y a =
              (v (e.val, false), v (e.val, true)) := by
      have ht := h e.val
      rw [graphStageDiscEndpointFactorBrane, ite_eq_left e.property] at ht
      obtain ⟨y, hy, w, hw, hwv⟩ := ht
      change w = (v (e.val, false), v (e.val, true)) at hwv
      obtain ⟨a, ha⟩ := hw
      exact ⟨y, hy, a, ha.trans hwv⟩
    have hC (d : StageEquatorDart s) :
        ∃ y : Circle, equatorBraneParam y = x d.val ∧
          ∃ a : TangentSpace (𝓡 1) y,
            mfderiv (𝓡 1) (𝓡 2) equatorBraneParam y a = v d.val := by
      rcases d with ⟨⟨e, b⟩, he⟩
      have ht := h e
      rw [graphStageDiscEndpointFactorBrane, ite_eq_right he] at ht
      have hp := (graphDiscEndpointProductBrane_tangentAt C C stageEndpointEquator_mdifferentiable
        stageEndpointEquator_mdifferentiable _ _).1 ht
      cases b
      · exact stageEndpointEquator_tangent_witness _ _ hp.1
      · exact stageEndpointEquator_tangent_witness _ _ hp.2
    choose pA hpA vA hvA using hA
    choose pC hpC vC hvC using hC
    let p : NativeStageCarrier s := (pA, pC)
    let a : TangentSpace (nativeStageModel s) p := (vA, vC)
    have hp : nativeStageParam s p = x := by
      funext ⟨e, b⟩
      by_cases he : e ∈ s
      · cases b
        · simpa only [nativeStageParam, dite_eq_left he, Bool.false_eq_true, ite_false, p]
            using congrArg Prod.fst (hpA ⟨e, he⟩)
        · simpa only [nativeStageParam, dite_eq_left he, ite_true, p]
            using congrArg Prod.snd (hpA ⟨e, he⟩)
      · exact (dite_eq_right he).trans (hpC ⟨(e, b), he⟩)
    have hv : mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p a = v := by
      funext ⟨e, b⟩
      by_cases he : e ∈ s
      · have hb := (stage_mfderiv_antidiagonal s p a ⟨e, he⟩).trans (hvA ⟨e, he⟩)
        cases b
        · exact congrArg Prod.fst hb
        · exact congrArg Prod.snd hb
      · exact (stage_mfderiv_equator s p a ⟨(e, b), he⟩).trans (hvC ⟨(e, b), he⟩)
    exact ⟨p, hp, v, ⟨a, hv⟩, rfl⟩

end JainFirst.NativeInterface.V2
