module

public import JainFirst.Floer.RoundDiscHamiltonianTransportMarked
public import JainFirst.Floer.RoundDiscProductTrineEquatorTangentAt
import all JainFirst.Floer.RoundDiscProductTrineEquatorTangentAt
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-! The exact prescribed pushforward complex structure and the literal
image of the original curved brane. Its intrinsic chart does not change. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 125000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

section ACS

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The actual target structure is the prescribed pushforward, not a
variable comparison structure with a coherence hypothesis. -/
def roundDiscHamiltonianPushACS (φ : M ≃ₘ⟮I, I⟯ M) (J : SmoothAlmostComplexStructure I M) :
    SmoothAlmostComplexStructure I M :=
  SmoothAlmostComplexStructure.pullback φ.symm J

theorem roundDiscHamiltonianPushACS_pullback (φ : M ≃ₘ⟮I, I⟯ M)
    (J : SmoothAlmostComplexStructure I M) :
    J = SmoothAlmostComplexStructure.pullback φ (roundDiscHamiltonianPushACS φ J) := by
  rw [roundDiscHamiltonianPushACS, ← SmoothAlmostComplexStructure.pullback_trans,
    φ.self_trans_symm, SmoothAlmostComplexStructure.pullback_refl]

end ACS

/-- Keep the very same intrinsic brane and charts; postcompose just its
physical embedding with the prescribed target map. -/
def roundDiscHamiltonianTransportBrane (φ : M ≃ₘ⟮I, I⟯ M) (b : BraneData I M) :
    BraneData I M :=
  { b with embedding := φ ∘ b.embedding }

theorem roundDiscHamiltonianTransportBrane_support (φ : M ≃ₘ⟮I, I⟯ M) (b : BraneData I M) :
    (roundDiscHamiltonianTransportBrane φ b).support = (φ : M → M) '' b.support := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨b.embedding z, ⟨z, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩

theorem roundDiscHamiltonianTransport_image_mem (φ : M ≃ₘ⟮I, I⟯ M) (L : Set M) (x : M) :
    x ∈ L ↔ φ x ∈ (φ : M → M) '' L := by
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, he⟩
  exact φ.injective he ▸ hy

/-- Literal physical image of an evaluation point. -/
def roundDiscHamiltonianTransportPoint (φ : M ≃ₘ⟮I, I⟯ M) {L : Set M} (x : L) :
    (φ : M → M) '' L :=
  ⟨φ x.val, (roundDiscHamiltonianTransport_image_mem φ L x.val).1 x.property⟩

/-- An actual brane tangent is sent to the actual derivative of the
prescribed image embedding, with no affine proxy for the brane. -/
theorem roundDiscHamiltonianTransportBrane_tangentAt [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M)
    (b : BraneData I M) (hb : ContMDiff b.model I ∞ b.embedding)
    (x : M) (v : TangentSpace I x) :
    (roundDiscHamiltonianTransportBrane φ b).TangentAt (φ x) (mfderiv I I φ x v) ↔
      b.TangentAt x v := by
  have hd (y : b.carrier) : mfderiv b.model I (φ ∘ b.embedding) y =
      (mfderiv I I φ (b.embedding y)).comp (mfderiv b.model I b.embedding y) :=
    mfderiv_comp y (φ.mdifferentiable (by simp) (b.embedding y)) ((hb y).mdifferentiableAt (by simp))
  constructor
  · rintro ⟨y, hy, z, hz, he⟩
    change b.carrier at y
    have hxy : b.embedding y = x := φ.injective hy
    subst x
    obtain ⟨w, hw⟩ := hz
    change TangentSpace b.model y at w
    change mfderiv b.model I (φ ∘ b.embedding) y w = z at hw
    change z = mfderiv I I φ (b.embedding y) v at he
    refine ⟨y, rfl, mfderiv b.model I b.embedding y w, ⟨w, rfl⟩, ?_⟩
    change mfderiv b.model I b.embedding y w = v
    apply (φ.isInvertible_mfderiv (x := b.embedding y) (by simp)).injective
    exact (DFunLike.congr_fun (hd y) w).symm.trans (hw.trans he)
  · rintro ⟨y, hy, z, hz, he⟩
    subst x
    obtain ⟨w, hw⟩ := hz
    change mfderiv b.model I b.embedding y w = z at hw
    change z = v at he
    refine ⟨y, rfl, mfderiv b.model I (φ ∘ b.embedding) y w, ⟨w, rfl⟩, ?_⟩
    change mfderiv b.model I (φ ∘ b.embedding) y w = mfderiv I I φ (b.embedding y) v
    rw [hd]
    change mfderiv I I φ (b.embedding y) (mfderiv b.model I b.embedding y w) = _
    rw [hw, he]

/-- Smoothness is for the literal original curved brane used by the
fixed trine × equator endpoint, not for a flattened replacement. -/
theorem contMDiff_roundTrineEquatorEndpointEmbedding :
    ContMDiff roundTrineEquatorEndpointBrane.model (triangleModel.prod (𝓡 2)) ∞
      roundTrineEquatorEndpointBrane.embedding := by
  have h₁ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) triangleModel ∞ (Subtype.val : TrineLevel → TrineProduct) :=
    isLagrangianEmbedding_trineLevel.isImmersion.contMDiff
  exact h₁.prodMap contMDiff_roundDiscEquatorEndpointBrane

end JainFirst.NativeInterface.V2
