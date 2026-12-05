module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Generic
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Interfaces
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Package FT: the image ends (agent `ift`)

Blueprint action `cylindrical-test-curves--image-end-residual-regularity`, package FT
(`research/agents/cyl_end_data/image_end/survey/PLAN.md`, §4). The frozen statement `ImageFrameTransport`
(`ImageEnd/Interfaces.lean:329`) is the instance of the generic transport `actualStripStateRegular_of_finalFrame`
(`Transport/Generic.lean`) at

* the original branes: the vertex brane `graphBranes G φ .vertex` and the end brane `nativeTraceEndStageBrane … (imageIndex
  edge s)`;
* the final-frame branes: `cobordismFixedBoundary_embeddingBrane` of the moved vertex embedding `imageLower` (literally
  `movedBrane` of the vertex brane by the time-one flow of `A`, because `A` has the height Hamiltonian of the image seed)
  and of the unchanged outgoing-image embedding `imageUpperEmbedding` (literally the end brane);
* the norm bound `K = 1`: the flow of the height Hamiltonian is a product of round rotations
  (`chordFlow_eq_productRotation_of_height`), whose differentials preserve the model norms
  (`TiltedTorus.mfderiv_productRotation`, `norm_cast_mfderiv_sphereRotation`).
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.ImageEnd

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D

/-- A differential applied to a vector, read in the model space, depends only on the map. -/
theorem mfderiv_apply_congr_fun {f g : Pt → Pt} (h : f = g) (z : Pt) (a : Fibre) :
    (mfderiv Iₛ Iₛ f z a : Fibre) = mfderiv Iₛ Iₛ g z a := by
  subst h
  rfl

/-- **The height flow is isometric in the model norms.** For every datum with the Hamiltonian of a height datum
whose chord field is the height field of `a`, the flow derivatives from time one have the two-sided bound `1`. -/
theorem chordFrameNormBound_one_of_height (a : D → Vec3) {A B : StripData σ}
    (hH : A.hamiltonian = B.hamiltonian)
    (hB : chordVectorField B = fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight a)) :
    ChordFrameNormBound A hσ 1 := by
  intro t _ z v
  let R := fun d : D ↦ sphereHeightRotation (a d) (t - 1)
  have hflow : chordFlow A 1 t = TiltedTorus.productRotation R := by
    rw [chordFlow_eq_of_hamiltonian hH]
    exact chordFlow_eq_productRotation_of_height B a hB 1 t
  have h₁ : (show Fibre from chordFinalFrameTransport A (hσ).isNondegenerate z t v) =
      mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) z v :=
    (chordFinalFrameTransport_apply A (hσ).isNondegenerate z t v).trans
      (mfderiv_apply_congr_fun hflow z v)
  have hNorm : ‖(show Fibre from mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) z v)‖ =
      ‖(show Fibre from v)‖ := by
    rw [Pi.norm_def, Pi.norm_def]
    congr 1
    apply Finset.sup_congr rfl
    intro d _
    apply Subtype.ext
    change ‖(mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) z v) d‖ = ‖v d‖
    rw [TiltedTorus.mfderiv_productRotation]
    exact norm_cast_mfderiv_sphereRotation (R d) (z d) (v d)
  have key : ‖tangentSpaceCastModel Iₛ (chordFlow A 1 t z)
      (chordFinalFrameTransport A (hσ).isNondegenerate z t v)‖ = ‖tangentSpaceCastModel Iₛ z v‖ :=
    (congrArg norm h₁).trans hNorm
  rw [key, one_mul]
  exact ⟨le_rfl, le_rfl⟩

variable (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

/-- The image seed has the height field of `a`. -/
theorem chordVectorField_imageSeed (a : D → Vec3) (s : Finset E) :
    chordVectorField (P a (imageIndex edge s)) =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight a) := by
  rfl

/-- **The norm hypothesis at the image ends**, with constant `1`. -/
theorem imageEnd_chordFrameNormBound (a : D → Vec3) (s : Finset E) (A : StripData σ)
    (hH : A.hamiltonian = (P a (imageIndex edge s)).hamiltonian) :
    ∃ K, 0 < K ∧ ChordFrameNormBound A hσ K :=
  ⟨1, one_pos, chordFrameNormBound_one_of_height a hH (chordVectorField_imageSeed edge hR a s)⟩

/-- The final-frame lower brane of the image end is the vertex brane moved by the time-one flow of `A`. -/
theorem embeddingBrane_imageLower_eq (a : D → Vec3) (s : Finset E) (A : StripData σ)
    (hH : A.hamiltonian = (P a (imageIndex edge s)).hamiltonian) :
    cobordismFixedBoundary_embeddingBrane (imageLower G φ edge hR a s) = movedBrane B₀ (chordFlow A 0 1) := by
  have hcoe : ⇑(imageLower G φ edge hR a s) = chordFlow A 0 1 ∘ vertexBraneParam G φ := by
    rw [coe_movedVertexEmbedding, chordFlow_eq_of_hamiltonian hH]
  change ({ B₀ with embedding := ⇑(imageLower G φ edge hR a s) } : BraneData Iₛ Pt) =
    { B₀ with embedding := chordFlow A 0 1 ∘ vertexBraneParam G φ }
  rw [hcoe]

/-- The final-frame upper brane of the image end is the end brane itself. -/
theorem embeddingBrane_imageUpper_eq (s : Finset E) :
    cobordismFixedBoundary_embeddingBrane (imageUpperEmbedding hR edge s) =
      nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s) := by
  change ({ nativeStageBrane (imageIndex edge s).1 with
      embedding := ⇑(imageUpperEmbedding hR edge s) } : BraneData Iₛ Pt) =
    { nativeStageBrane (imageIndex edge s).1 with
      embedding := nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s) }
  rw [coe_imageUpperEmbedding]

/-- The lower tangent correspondence of the image end. -/
theorem imageLower_tangentAt_iff (a : D → Vec3) (s : Finset E) (A : StripData σ)
    (hH : A.hamiltonian = (P a (imageIndex edge s)).hamiltonian) (z : Pt) (v : TangentSpace Iₛ z) :
    (cobordismFixedBoundary_embeddingBrane (imageLower G φ edge hR a s)).TangentAt z v ↔
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex).TangentAt (chordFlow A 1 0 z) (chordFinalFrameTransport A (hσ).isNondegenerate z 0 v) := by
  rw [embeddingBrane_imageLower_eq G φ edge hR a s A hH]
  exact movedBrane_chordFlow_tangentAt_iff A hσ B₀
    (fun y ↦ ((graphBranes_embedded G φ JainFirst.Floer.V2.Label.vertex).1 y).mdifferentiableAt (by simp)) z v

/-- The upper tangent correspondence of the image end. -/
theorem imageUpper_tangentAt_iff (s : Finset E) (z : Pt) (v : TangentSpace Iₛ z) :
    (cobordismFixedBoundary_embeddingBrane (imageUpperEmbedding hR edge s)).TangentAt z v ↔
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s)).TangentAt z v := by
  rw [embeddingBrane_imageUpper_eq edge hR s]

/-- **Package FT (closing theorem).** Regularity of the final-frame strip with the two embedding branes gives
regularity of the original image-end strip with the vertex brane and the end brane, in the transported chart. -/
theorem imageFrameTransport : ImageFrameTransport G φ edge hR := by
  intro a s A hH δ x y u hv
  obtain ⟨x', y', v, hvmap, hreg⟩ := hv
  exact actualStripStateRegular_of_finalFrame A hσ B₀
    (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s))
    (cobordismFixedBoundary_embeddingBrane (imageLower G φ edge hR a s))
    (cobordismFixedBoundary_embeddingBrane (imageUpperEmbedding hR edge s))
    (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex)
    (nativeTraceEndStageBrane_support hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s))
    (imageLower_tangentAt_iff G φ edge hR a s A hH) (imageUpper_tangentAt_iff edge hR s)
    (imageEnd_chordFrameNormBound edge hR a s A hH) u v hvmap hreg

end JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport
