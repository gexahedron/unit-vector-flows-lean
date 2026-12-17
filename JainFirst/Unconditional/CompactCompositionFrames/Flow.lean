module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.CompactCompositionFrames.Straighten
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-! Extend the selected chord flow and its inverse from the compact sphere product into the ambient vector space. The outgoing Hamiltonian may mix the dart coordinates. -/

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


local notation "Ambient" => (D → Vec3)

/-- A smooth extension of the ambient reading of a time-dependent map. -/
theorem extend_flow (f : ℝ → Target → Target)
    (hf : ContMDiff ((𝓘(ℝ)).prod Iₛ) Iₛ ∞ (fun q : ℝ × Target ↦ f q.1 q.2)) :
    ∃ g : ℝ × Ambient → Ambient, ContDiff ℝ ∞ g ∧
      ∀ t ∈ Width, ∀ x, g (t,incl x) = incl (f t x) := by
  let i := incl
  let _ : Nonempty Target := ⟨fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩⟩
  obtain ⟨W,hW,hiW,_,r,hr,hri⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let O : Set (ℝ × Ambient) := univ ×ˢ W
  let b : ℝ × Ambient → Target := fun q ↦ f q.1 (r q.2)
  have hb : ContMDiffOn 𝓘(ℝ,ℝ × Ambient) Iₛ ∞ b O := by
    have ht : ContMDiffOn 𝓘(ℝ,ℝ × Ambient) 𝓘(ℝ) ∞
        (fun q : ℝ × Ambient ↦ q.1) O := contDiff_fst.contMDiff.contMDiffOn
    have hrp : ContMDiffOn 𝓘(ℝ,ℝ × Ambient) Iₛ ∞
        (fun q : ℝ × Ambient ↦ r q.2) O :=
      hr.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h.2)
    exact hf.comp_contMDiffOn (ht.prodMk hrp)
  have hi : ContDiffOn ℝ ∞ (i ∘ b) O := (i.contMDiff.comp_contMDiffOn hb).contDiffOn
  have hO : IsOpen O := isOpen_univ.prod hW
  have hK : IsCompact (Width ×ˢ range i) :=
    isCompact_Icc.prod (isCompact_range i.contMDiff.continuous)
  obtain ⟨χ,hχ,_,hχone,_,hχO⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hO (prod_mono (subset_univ _) hiW)
  refine ⟨_,hi.contDiff_smul_of_tsupport_subset hO hχ.contDiffOn hχO,?_⟩
  intro t ht x
  have hχt : χ (t,i x) = 1 := (hχone (t,i x) ⟨ht,mem_range_self x⟩).self_of_nhds
  change χ (t,i x) • i (f t (r (i x))) = i (f t x)
  rw [hχt,one_smul,hri]

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (C : ChordFlowCoordinates P L₀ L₁ γ V)

/-- No factorisation of the Hamiltonian into independent rotations is required. -/
structure AmbientFlow where
  forward : ℝ × (D → Vec3) → (D → Vec3)
  backward : ℝ × (D → Vec3) → (D → Vec3)
  smooth : ContDiff ℝ ∞ forward
  back_smooth : ContDiff ℝ ∞ backward
  read : ∀ t ∈ Width, ∀ x, forward (t,incl x) = incl (C.flow t x)
  read_back : ∀ t ∈ Width, ∀ x, backward (t,incl x) = incl (C.back t x)

theorem ambientFlow_exists : Nonempty (AmbientFlow C) := by
  obtain ⟨f,hf,hef⟩ := extend_flow C.flow C.flow_smooth
  obtain ⟨g,hg,heg⟩ := extend_flow C.back C.back_smooth
  exact ⟨⟨f,g,hf,hg,hef,heg⟩⟩

end JainFirst.Unconditional.CompactCompositionFrames
