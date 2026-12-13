module
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndCoverage.Core
public import JainFirst.Unconditional.CompactEndPhase.Paper
public import JainFirst.Unconditional.MovingEndCoverage.Core
public import JainFirst.Unconditional.MovingEndCoverage.Newton
public import JainFirst.Unconditional.CompactEndFrames.Equation

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The factorization extends to the fixed completed tube by density on the original radius. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactCoverExtendFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactCoverExtendDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverExtendDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverExtendJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactEndFrames
  JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionFrames
  JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "cut" => (|e.length|+2)
local notation "jetP" => (Jet × (Fibre × ℝ))
local notation "Tgt" => StripLp (E := Fibre) 4
variable (L : ℝ) (hL : W.start ≤ L)
set_option quotPrecheck false
local notation "eqn" => (W.equation L hL)
local notation "State" => StripW1p δ (W.equation L hL).planes 4


variable (B : Fields W)

local notation "atVal" => (atPoint W L hL)
local notation "jetMap" => (localizedJet δ cut (eqn).planes)
local notation "symb" => (symbolAt W L hL B)

theorem factor_extend {r k : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hrt : r < B.r)
    (hl : ∀ᵐ z ∂ν, ∀ u ∈ ball (0 : Fibre × ℝ) r, ∀ v ∈ ball 0 r,
      ‖symb z u - symb z v‖ ≤ k * ‖u - v‖)
    (x : State × ℝ) (hx : ∀ z, ‖atVal z x‖ < r) :
    Factors (W.joint L hL) jetMap atVal symb x := by
  obtain ⟨x,σ⟩ := x
  have hσ : ‖σ‖ < r := (norm_snd_le (atVal 0 (x,σ))).trans_lt (hx 0)
  have hc : σ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ((Real.norm_eq_abs σ) ▸ hσ.trans_le hr₁)
  let V := (eqn).tube.fullBoundedValue ⁻¹' ball 0 B.r
  have hopen : IsOpen V := isOpen_ball.preimage (eqn).tube.fullBoundedValue.continuous
  have hv : x ∈ V := by
    apply mem_ball_zero_iff.mpr
    refine lt_of_le_of_lt ?_ hrt
    apply (BoundedContinuousFunction.norm_le hr.le).mpr
    exact fun z ↦ (norm_fst_le (atVal z (x,σ))).trans (hx z).le
  have hreg : x ∈ (eqn).tube.region := by
    rw [(eqn).tube.region_eq_fullBoundedValue_preimage,(eqn).tube_radius]
    exact ball_subset_ball B.le hv
  have hclose : (x,σ) ∈ closure (((eqn).tube.core ∩ V) ×ˢ ({σ} : Set ℝ)) := by
    rw [closure_prod_eq]
    refine ⟨_root_.mem_closure_iff.2 ?_,subset_closure (mem_singleton _)⟩
    intro V₁ hW hw
    obtain ⟨y,⟨hy,hy'⟩,hmem⟩ := _root_.mem_closure_iff.mp
      ((eqn).tube.region_subset_closure_core hreg) (V₁ ∩ V) (hW.inter hopen) ⟨hw,hv⟩
    exact ⟨y,hy,hmem,hy'⟩
  apply close_factor (W.joint L hL) jetMap atVal symb hclose
  · exact (W.smooth L hL).continuousOn.continuousAt
      (((eqn).tube.region_isOpen.prod isOpen_univ).mem_nhds ⟨hreg,mem_univ _⟩)
  · filter_upwards [hl] with z hz
    let q := atVal z (x,σ)
    have hq : q ∈ ball (0 : Fibre × ℝ) r := mem_ball_zero_iff.mpr (hx z)
    refine Metric.continuousAt_iff'.2 ?_
    intro ε hε
    have hu : Tendsto (fun u : Fibre × ℝ ↦ k * ‖u - q‖) (𝓝 q) (𝓝 0) := by
      simpa only [id_eq,sub_self,norm_zero,mul_zero] using!
        ((tendsto_id : Tendsto (fun u : Fibre × ℝ ↦ u) (𝓝 q) (𝓝 q)).sub_const q).norm.const_mul k
    filter_upwards [isOpen_ball.mem_nhds hq,hu.eventually (gt_mem_nhds hε)] with v hv' hb
    rw [dist_eq_norm]
    exact (hz _ hv' _ hq).trans_lt hb
  · rintro ⟨y,τ⟩ ⟨⟨hy,hy'⟩,hτ⟩
    change τ = σ at hτ
    subst τ
    apply factor_core W L hL B hy hc
    intro z
    change ‖((eqn).tube.fullBoundedValue y z,σ)‖ < B.r
    rw [Prod.norm_def]
    exact max_lt (((eqn).tube.fullBoundedValue y).norm_coe_le_norm z |>.trans_lt
      (mem_ball_zero_iff.mp hy')) (hσ.trans hrt)

end JainFirst.Unconditional.CompactEndCoverage
