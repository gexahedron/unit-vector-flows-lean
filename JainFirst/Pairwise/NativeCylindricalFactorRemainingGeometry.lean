module

public import JainFirst.Pairwise.CylindricalGraphBraneAttachmentRemaining
public import JainFirst.Pairwise.NativeStageAreaSupport
public import JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex
import all JainFirst.Pairwise.NativeStageAreaSupport
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# The untouched factor inside its original full graph stage

Fixing the selected edge at a literal antidiagonal point inserts every
remaining original sphere coordinate into `edgeStage (insert edge s)`.
The full product parametrization has exactly that original support. The
slice preserves the actual sum of sphere area forms, including when the
remaining coordinate type is empty.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 NativeCylindricalReindex NativeCylindricalGraph
open CylindricalGraphBraneAttachment GraphCoefficients.NativeStageSupport
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "RD" => RemainingDart edge
local notation "Iᵣ" => sphereProductModel RD
local notation "Iₛ" => sphereProductModel (Dart E)

/-- The bundled remaining embedding has the same actual Lagrangian map
as the original native remaining parametrization. -/
theorem remainingEmbedding_lagrangian (s : Finset E) :
    (sphereProductForm_isSymplectic RD).isNondegenerate.IsLagrangianEmbedding
      (nativeStageModel (remainingActive edge s))
      (remainingEmbedding edge s : NativeStageCarrier (remainingActive edge s) → RD → UnitSphere) := by
  have he : (remainingEmbedding edge s : NativeStageCarrier (remainingActive edge s) → RD → UnitSphere) =
      remainingParam edge s := funext (remainingEmbedding_apply edge s)
  rw [he]
  exact remainingParam_isLagrangian edge s

/-- The same bundled embedding pulls the actual remaining sphere form
back to zero. This supplies the literal integration premise. -/
theorem remainingEmbedding_pullback_zero (s : Finset E) :
    mpullback (nativeStageModel (remainingActive edge s)) Iᵣ (remainingEmbedding edge s)
      (sphereProductForm RD).val = 0 :=
  mpullback_eq_zero_of_isLagrangianMap _ (remainingEmbedding_lagrangian edge s).isLagrangianMap

/-- The literal full-stage product before insertion into the original dart
positions: the selected antidiagonal sphere and the original remaining factor. -/
def remainingStageProductParam (s : Finset E)
    (z : UnitSphere × NativeStageCarrier (remainingActive edge s)) : Compact edge :=
  ((z.1, -z.1), remainingEmbedding edge s z.2)

theorem remainingStageProductParam_isSmoothEmbedding (s : Finset E) :
    IsSmoothEmbedding ((𝓡 2).prod (nativeStageModel (remainingActive edge s)))
      (compactModel edge) ∞ (remainingStageProductParam edge s) :=
  isLagrangianEmbedding_antidiagonal.isSmoothEmbedding.prodMap
    (remainingEmbedding edge s).isSmoothEmbedding

/-- No selected or unselected point of the original full stage is lost. -/
theorem remainingStageProductParam_range (s : Finset E) :
    range (remainingStageProductParam edge s) =
      compactSupport edge (edgeStage (insert edge s)) := by
  rw [compactSupport_stage_insert]
  ext z
  constructor
  · rintro ⟨⟨p, q⟩, rfl⟩
    refine ⟨by simp [remainingStageProductParam], ?_⟩
    change remainingParam edge s q ∈ remainingStage edge s
    rw [← remainingParam_range]
    exact mem_range_self q
  · rintro ⟨hp, hq⟩
    rw [← remainingParam_range edge s] at hq
    obtain ⟨q, hq⟩ := hq
    refine ⟨(z.1.1, q), ?_⟩
    apply Prod.ext
    · change (z.1.1, -z.1.1) = z.1
      apply Prod.ext
      · rfl
      · have h := congrArg Neg.neg hp
        simpa only [neg_neg] using h
    · exact hq

/-- The same product embedded into the original, unaltered graph ambient. -/
def remainingStageFullEmbedding (s : Finset E) :
    SmoothEmbedding ((𝓡 2).prod (nativeStageModel (remainingActive edge s))) Iₛ ∞
      (UnitSphere × NativeStageCarrier (remainingActive edge s)) ((Dart E → UnitSphere)) :=
  SmoothEmbedding.ofIsSmoothEmbedding
    (assemble edge ∘ remainingStageProductParam edge s)
    ((coordinateDiffeomorph edge).symm.isSmoothEmbedding_comp (by simp)
      (remainingStageProductParam_isSmoothEmbedding edge s))

theorem remainingStageFullEmbedding_apply (s : Finset E)
    (z : UnitSphere × NativeStageCarrier (remainingActive edge s)) :
    remainingStageFullEmbedding edge s z =
      assemble edge ((z.1, -z.1), remainingEmbedding edge s z.2) :=
  SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _

theorem remainingStageFullEmbedding_range (s : Finset E) :
    range (remainingStageFullEmbedding edge s) = edgeStage (insert edge s) := by
  change range (assemble edge ∘ remainingStageProductParam edge s) = _
  rw [range_comp, remainingStageProductParam_range, image_assemble_support]

/-- The actual smooth embedded structure on the literal original stage
support. This is derived from its native carrier, rather than supplied. -/
theorem remainingNativeStage_support_isSmoothEmbedding (s : Finset E) :
    letI := nativeStageSupportCharts s
    IsSmoothEmbedding (nativeStageModel s) Iₛ ∞
      (Subtype.val : edgeStage s → (Dart E → UnitSphere)) := by
  let := nativeStageSupportCharts s
  have := nativeStageSupport_isManifold s
  rw [← nativeStageSupportDiffeomorph_val s]
  exact TauCeti.isSmoothEmbedding_comp_diffeomorph (nativeStageSupportDiffeomorph s)
    (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding

/-- The physical insertion with the selected antidiagonal point fixed. -/
def remainingStageSlice (p : UnitSphere) : C((RD → UnitSphere), (Dart E → UnitSphere)) :=
  ⟨fun q ↦ assemble edge ((p, -p), q),
    (contMDiff_assemble edge).continuous.comp
      (continuous_const.prodMk continuous_id)⟩

theorem remainingStageSlice_smooth (p : UnitSphere) :
    ContMDiff Iᵣ Iₛ ∞ (remainingStageSlice edge p) :=
  (contMDiff_assemble edge).comp (contMDiff_const.prodMk contMDiff_id)

theorem remainingStageSlice_mem (s : Finset E) (p : UnitSphere)
    (q : range (remainingEmbedding edge s)) :
    remainingStageSlice edge p q.val ∈ edgeStage (insert edge s) := by
  obtain ⟨n, hn⟩ := q.property
  rw [← remainingStageFullEmbedding_range edge s]
  exact ⟨(p, n), by rw [remainingStageFullEmbedding_apply, hn]; rfl⟩

/-- The frozen selected pair contributes zero to relative integration. -/
theorem remainingStageSlice_mpullback (p : UnitSphere) :
    mpullback Iᵣ Iₛ (remainingStageSlice edge p)
      (sphereProductForm (Dart E)).val = (sphereProductForm RD).val := by
  have hform : mpullback (compactModel edge) Iₛ (assemble edge)
      (sphereProductForm (Dart E)).val = (compactForm edge).val := by
    exact congrArg (fun f : SmoothTwoForm (compactModel edge) (Compact edge) ↦ f.val)
      (assemble_mpullback edge)
  have hs : ContMDiff Iᵣ (compactModel edge) ∞
      (fun q : RD → UnitSphere ↦ ((p, -p), q)) := contMDiff_const.prodMk contMDiff_id
  change mpullback Iᵣ Iₛ
    (assemble edge ∘ fun q : RD → UnitSphere ↦ ((p, -p), q)) _ = _
  rw [mpullback_comp
    (hs.mdifferentiable (by simp))
    ((contMDiff_assemble edge).mdifferentiable (by simp)), hform]
  change mpullback Iᵣ (compactModel edge)
    (fun q : RD → UnitSphere ↦ ((p, -p), q))
    ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm RD)).val = _
  have h := (contMDiff_const.prodMk contMDiff_id :
    ContMDiff Iᵣ (compactModel edge) ∞
      (fun q : RD → UnitSphere ↦ ((p, -p), q))).mdifferentiable (by simp)
  rw [SmoothTwoForm.prod_def, SmoothForm.add_toRoughForm, SmoothForm.coe_mpullback,
    SmoothForm.coe_mpullback, mpullback_add,
    ← mpullback_comp h mdifferentiable_fst, ← mpullback_comp h mdifferentiable_snd]
  change mpullback Iᵣ ((𝓡 2).prod (𝓡 2))
      (fun _ : RD → UnitSphere ↦ (p, -p)) (sphereAreaForm.prod sphereAreaForm).val +
    mpullback Iᵣ Iᵣ id (sphereProductForm RD).val = _
  have hc : mpullback Iᵣ ((𝓡 2).prod (𝓡 2))
      (fun _ : RD → UnitSphere ↦ (p, -p)) (sphereAreaForm.prod sphereAreaForm).val = 0 := by
    funext x
    ext v
    rw [mpullback_apply, mfderiv_const]
    exact ((sphereAreaForm.prod sphereAreaForm).val (p, -p)).map_zero
  rw [hc, mpullback_id, zero_add]

/-- The resulting pair map keeps the full original graph stage as target. -/
def remainingStageSlicePairMap (s : Finset E) (p : UnitSphere) :
    TopPair.ofSubset (X := TopCat.of (RD → UnitSphere))
      (range (remainingEmbedding edge s)) ⟶
        GraphCoefficients.stagePair (insert edge s) :=
  TopPair.ofSubsetMap (TopCat.ofHom (remainingStageSlice edge p))
    (fun q hq ↦ remainingStageSlice_mem edge s p ⟨q, hq⟩)

end JainFirst.Pairwise.NativeCylindricalFactor
