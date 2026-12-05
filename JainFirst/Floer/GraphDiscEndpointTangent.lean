module

public import JainFirst.Floer.GraphDiscEndpointBranes
public import TauCeti.Geometry.Manifold.MFDeriv.Pi
import all JainFirst.Floer.GraphDiscEndpointBranes
import all JainFirst.NativeInterface.V2.Data

/-!
# Actual embedded tangents of the retained product branes

The tangent predicate is the original `BraneData.TangentAt`.  Its witnesses
are points of the original intrinsic carriers and derivatives of their
literal embeddings.  No replacement tangent plane is introduced.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Product

variable {E₁ E₂ H₁ H₂ M₁ M₂ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  [MetricSpace M₁] [ChartedSpace H₁ M₁]
  [MetricSpace M₂] [ChartedSpace H₂ M₂]

/-- The original product tangent condition splits into the two original
embedded tangent conditions, including all actual preimage witnesses. -/
theorem graphDiscEndpointProductBrane_tangentAt
    (B₁ : BraneData I₁ M₁) (B₂ : BraneData I₂ M₂)
    (h₁ : MDifferentiable B₁.model I₁ B₁.embedding)
    (h₂ : MDifferentiable B₂.model I₂ B₂.embedding)
    (x : M₁ × M₂) (v : TangentSpace (I₁.prod I₂) x) :
    (graphDiscEndpointProductBrane B₁ B₂).TangentAt x v ↔
      B₁.TangentAt x.1 v.1 ∧ B₂.TangentAt x.2 v.2 := by
  have hD (y : B₁.carrier × B₂.carrier) :
      mfderiv (B₁.model.prod B₂.model) (I₁.prod I₂)
        (fun a : B₁.carrier × B₂.carrier ↦ (B₁.embedding a.1, B₂.embedding a.2)) y =
      (mfderiv B₁.model I₁ B₁.embedding y.1).prodMap
        (mfderiv B₂.model I₂ B₂.embedding y.2) :=
    mfderiv_prodMap (h₁ y.1) (h₂ y.2)
  constructor
  · rintro ⟨y, hy, w, hw, hwv⟩
    change w = v at hwv
    subst w
    change v ∈ (mfderiv (B₁.model.prod B₂.model) (I₁.prod I₂)
      (fun a : B₁.carrier × B₂.carrier ↦ (B₁.embedding a.1, B₂.embedding a.2)) y).range at hw
    rw [hD] at hw
    obtain ⟨a, ha⟩ := hw
    exact ⟨⟨y.1, congrArg Prod.fst hy, v.1,
      ⟨a.1, congrArg Prod.fst ha⟩, rfl⟩,
      ⟨y.2, congrArg Prod.snd hy, v.2, ⟨a.2, congrArg Prod.snd ha⟩, rfl⟩⟩
  · rintro ⟨⟨y₁, hy₁, w₁, hw₁, hv₁⟩, ⟨y₂, hy₂, w₂, hw₂, hv₂⟩⟩
    change w₁ = v.1 at hv₁
    change w₂ = v.2 at hv₂
    obtain ⟨a₁, ha₁⟩ := hw₁
    obtain ⟨a₂, ha₂⟩ := hw₂
    refine ⟨(y₁, y₂), Prod.ext hy₁ hy₂, v, ?_, rfl⟩
    change v ∈ (mfderiv (B₁.model.prod B₂.model) (I₁.prod I₂)
      (fun a : B₁.carrier × B₂.carrier ↦ (B₁.embedding a.1, B₂.embedding a.2)) (y₁, y₂)).range
    rw [hD]
    exact ⟨(a₁, a₂), Prod.ext (ha₁.trans hv₁) (ha₂.trans hv₂)⟩

end Product

section Pi

variable {ι E H M : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

/-- The derivative of the literal finite product embedding is exactly
the family of original embedding derivatives. -/
theorem graphDiscEndpointPiBrane_mfderiv
    (B : ι → BraneData I M)
    (hB : ∀ i, MDifferentiable (B i).model I (B i).embedding)
    (y : ∀ i, (B i).carrier)
    (v : TangentSpace (ModelWithCorners.pi fun i ↦ (B i).model) y) (i : ι) :
    mfderiv (ModelWithCorners.pi fun i ↦ (B i).model)
      (ModelWithCorners.pi fun _ : ι ↦ I)
      (fun a j ↦ (B j).embedding (a j)) y v i =
      mfderiv (B i).model I (B i).embedding (y i) (v i) := by
  have h (j : ι) := ((hB j (y j)).hasMFDerivAt).comp y
    (TauCeti.hasMFDerivAt_apply (I := fun k ↦ (B k).model) j y)
  exact congrArg (fun A : (∀ j, (B j).modelSpace) →L[ℝ] (ι → E) ↦ A v i)
    (TauCeti.hasMFDerivAt_pi h).mfderiv

/-- The full original embedded tangent of a finite product is exactly
the coordinatewise original tangent, with one common product preimage. -/
theorem graphDiscEndpointPiBrane_tangentAt
    (B : ι → BraneData I M)
    (hB : ∀ i, MDifferentiable (B i).model I (B i).embedding)
    (x : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x) :
    (graphDiscEndpointPiBrane B).TangentAt x v ↔
      ∀ i, (B i).TangentAt (x i) (v i) := by
  constructor
  · rintro ⟨y, hy, w, hw, hwv⟩ i
    change w = v at hwv
    subst w
    obtain ⟨a, ha⟩ := hw
    refine ⟨y i, congrFun hy i, v i, ⟨a i, ?_⟩, rfl⟩
    exact (graphDiscEndpointPiBrane_mfderiv B hB y a i).symm.trans (congrFun ha i)
  · intro h
    have h' (i : ι) : ∃ y : (B i).carrier, (B i).embedding y = x i ∧
        ∃ a : TangentSpace (B i).model y,
          mfderiv (B i).model I (B i).embedding y a = v i := by
      obtain ⟨y, hy, w, hw, hwv⟩ := h i
      change w = v i at hwv
      obtain ⟨a, ha⟩ := hw
      exact ⟨y, hy, a, ha.trans hwv⟩
    choose y hy a ha using h'
    refine ⟨y, funext hy, v, ⟨a, ?_⟩, rfl⟩
    funext i
    exact (graphDiscEndpointPiBrane_mfderiv B hB y a i).trans (ha i)

end Pi

end JainFirst.NativeInterface.V2
