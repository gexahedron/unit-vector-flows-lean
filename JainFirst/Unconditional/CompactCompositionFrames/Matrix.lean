module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.CompactCompositionFrames.Tangent
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-! Act on the straightened tangent frames by the vertical derivative of the actual chord flow. The resulting features have compact range for a fixed matched chord. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {D : Type} [Fintype D]
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)


variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {C : ChordFlowCoordinates P L₀ L₁ γ V}
  (F : AmbientFlow C)
local notation "Amb" => (D → Vec3)

def AmbientFlow.features (c : Target) : Set Base := F.push '' rotationFeatures c

theorem AmbientFlow.compact_features (c : Target) : IsCompact (F.features c) :=
  (isCompact_rotationFeatures c).image F.push_smooth.continuous

theorem AmbientFlow.features_actual (c : Target) {f : Base} (hf : f ∈ F.features c) :
    ActualFrameFeature incl f := by
  obtain ⟨g,hg,rfl⟩ := hf
  refine F.push_actual ?_ (actualFrameFeature_rotationFeature c hg)
  obtain ⟨⟨t,M⟩,⟨ht,_⟩,rfl⟩ := hg
  exact ht

theorem AmbientFlow.features_bound (c : Target) :
    ∃ B, ∀ f ∈ F.features c, ‖f.2.2‖ ≤ B :=
  (F.compact_features c).exists_bound_of_continuousOn
    (continuous_snd.comp continuous_snd).continuousOn

theorem rotPos_smooth (c : Target) : ContDiff ℝ ∞ (rotPos c) := by
  refine contDiff_pi.mpr fun d ↦ ?_
  have h : ContDiff ℝ ∞ (fun M : D → M₃ ↦ M d) := contDiff_pi.mp contDiff_id d
  have hh := (eL).symm.contDiff.comp
    ((mulVecBil.contDiff.comp h).clm_apply (contDiff_const (c := rawPt (c d))))
  convert hh using 1
  funext M
  simp only [Function.comp_apply, mulVecBil_apply, rotPos]

def physicalMatrix (c : Target) (ρ : AmbientFlow C) (q : ℝ × (D → M₃)) :=
  (ρ.push (rotationFeature c q)).2.2

theorem physicalMatrix_smooth (c : Target) (ρ : AmbientFlow C) :
    ContDiff ℝ ∞ (physicalMatrix c ρ) := by
  have h : ContDiff ℝ ∞ (rotationFeature c) := contDiff_fst.prodMk
    (((rotPos_smooth c).comp contDiff_snd).prodMk
      ((RotationField.readMap c).contDiff.comp contDiff_snd))
  exact contDiff_snd.comp (contDiff_snd.comp (ρ.push_smooth.comp h))

def matrixField (c : Target) (ρ : AmbientFlow C) (A : C(Square,D → M₃)) :
    C(Square,Fibre →L[ℝ] (D → Vec3)) :=
  ⟨fun q ↦ physicalMatrix c ρ ((q.2 : ℝ),A q),
    (physicalMatrix_smooth c ρ).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk A.continuous)⟩

theorem matrix_features (c : Target) (ρ : AmbientFlow C) (Y : C(Square,Target))
    (A : C(Square,D → M₃))
    (hm : ∀ q d, A q d ∈ SO₃)
    (ht : ∀ q d, A q d *ᵥ rawPt (c d) = rawPt (C.straightC Y q d))
    (q : Square) :
    cobordismFixedBoundaryFeature incl Y (matrixField c ρ A) q ∈ ρ.features c := by
  have he : rotPos c (A q) = incl (C.straightC Y q) := by
    funext d
    apply (eL).injective
    simp only [rotPos, ContinuousLinearEquiv.apply_symm_apply, sphereIncl_apply]
    exact ht q d
  refine ⟨rotationFeature c ((q.2 : ℝ), A q), ⟨((q.2 : ℝ),A q),⟨q.2.property,hm q⟩,rfl⟩,?_⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change ρ.forward ((q.2 : ℝ),rotPos c (A q)) = incl (Y q)
  rw [he, ρ.read _ q.2.property]
  exact congrArg incl (C.flow_back _ _)

theorem ambient_of_features (c : Target) (Y : C(Square,Target))
    (A : C(Square,Fibre →L[ℝ] (D → Vec3)))
    (hs : ContDiffOn ℝ ∞ (stripMap A) S₀)
    (hf : ∀ q, cobordismFixedBoundaryFeature incl Y A q ∈ F.features c) :
    ∃ Fr : CobordismFixedBoundaryAmbientFrame incl Y, Fr.matrix = A := by
  have hh (q) : ∃ e : Fibre ≃L[ℝ] TangentSpace Iₛ (Y q),
      ∀ v, A q v = mfderiv Iₛ 𝓘(ℝ, D → Vec3) incl (Y q) (e v) := by
    obtain ⟨x,hx,h⟩ := F.features_actual c (hf q)
    have he : x = Y q := by
      change incl x = incl (Y q) at hx
      funext d
      apply Subtype.ext
      simpa only [sphereIncl_apply] using congrFun hx d
    subst x
    exact h
  choose e he using hh
  exact ⟨⟨e,A,he,hs⟩,rfl⟩

end JainFirst.Unconditional.CompactCompositionFrames
