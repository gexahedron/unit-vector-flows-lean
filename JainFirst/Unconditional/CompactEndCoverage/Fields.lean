module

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

/-! One compact coefficient domain supplies the state and parameter estimates along the whole end. -/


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

local instance compactCoverFieldsFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactCoverFieldsDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverFieldsDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverFieldsJetProper : ProperSpace Jet := by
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


structure Fields where
  U : Set Jet
  r : ℝ
  pos : 0 < r
  le : r ≤ W.coefficients.radius
  isOpen : IsOpen U
  contains : W.coefficients.backgroundSet ⊆ U
  principal : jetP → Fibre →L[ℝ] Fibre
  zeroth : jetP → Fibre
  principal_smooth : ContDiffOn ℝ ∞ principal (U ×ˢ ball (0:Fibre × ℝ) r)
  zeroth_smooth : ContDiffOn ℝ ∞ zeroth (U ×ˢ ball (0:Fibre × ℝ) r)
  native : ∀ l hl, ∀ z ∈ openStrip, ∀ x ∈ ball (0:Fibre) r, ∀ σ ∈ Ioo (-1:ℝ) 1,
    principal ((W.equation l hl).background z,x,σ) =
        (W.equation l hl).tube.continuationPrincipalInFrame (R.datum (e.length+σ)) z x ∧
    zeroth ((W.equation l hl).background z,x,σ) =
        (W.equation l hl).tube.continuationZerothResidualInFrame (R.datum (e.length+σ)) z x

def clock (x : Feature) : Point := (x.1,x.2.1)

theorem read_clock (z : Point) (hz : z ∈ S₀) :
    clock (stripMap (eqn).features z) = (continuationBoundedLength cut z.1,z.2) := by
  change clock (stripMap (W.atLength L hL).sectionAt.features z) = _
  rw [(W.atLength L hL).features_eq]
  exact Prod.ext (congrFun W.clock_eq z) (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))

theorem common_domain {O : Set Amb} (hO : IsOpen O) (hiO : range J ⊆ O) :
    ∃ (U : Set Jet) (r : ℝ), IsOpen U ∧ W.coefficients.backgroundSet ⊆ U ∧ 0 < r ∧
      r ≤ W.coefficients.radius ∧ (U ×ˢ ball (0:Fibre) r ⊆ domain W.coefficients.readout O) := by
  refine exists_uniformCoefficientDomain W.coefficients.readout W.coefficients.readout_smooth hO
    W.coefficients.backgroundSet_compact ?_ W.coefficients.radius_pos
  intro x hx
  rw [W.coefficients.backgroundSet_eq] at hx
  obtain ⟨y,hy,_⟩ := W.coefficients.featureSet_actual x.1 hx.1
  refine ⟨W.coefficients.readout_injective _ hx.1,?_⟩
  rw [W.frameFeature_eq] at hy
  rw [(W.readout_centre _ hx.1).1,← hy]
  exact hiO (mem_range_self _)

theorem exists_fields : Nonempty (Fields W) := by
  obtain ⟨O,hO,hiO,_,ρ,hρ,hleft⟩ := (J).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  obtain ⟨U,r,hU,hKU,hr,hrle,hDom⟩ := common_domain W hO hiO
  let q := W.coefficients.readout
  let data := fun p : Param ↦ selectedCompactRelativeData R.forward R.reverse R.bf R.br p.1 p.2
  let G := parameterPrincipal q clock (parameterAmbientStructure (J) ρ data)
  let H := parameterZeroth q clock (parameterAmbientStructure (J) ρ data)
    (parameterAmbientHamiltonian (J) ρ data)
  have hc : ContDiff ℝ ∞ (clock (E := E)) := contDiff_fst.prodMk contDiff_snd.fst
  have hJ := contDiffOn_parameterAmbientStructure (J) ρ data hO (J).contMDiff hρ
    (selectedCompactRelativeData_jointSmooth_structure R.forward R.reverse R.bf R.br)
  have hXH := contDiffOn_parameterAmbientHamiltonian (J) ρ data
    (sphereProductForm_isSymplectic D).isNondegenerate (J).contMDiff hρ
    (selectedCompactRelativeData_jointSmooth_hamiltonian R.forward R.reverse R.bf R.br)
  obtain ⟨hG,hH⟩ := contDiffOn_parameterCoefficients q clock W.coefficients.readout_smooth hc hJ hXH
  let τ := e.length
  let a := fun x : jetP ↦ ((τ + x.2.2,R.c),x.1,x.2.1)
  have ha : ContDiff ℝ ∞ a :=
    ((contDiff_const.add contDiff_snd.snd).prodMk contDiff_const).prodMk
      (contDiff_fst.prodMk contDiff_snd.fst)
  have hm : MapsTo a (U ×ˢ ball (0:Fibre × ℝ) r) (univ ×ˢ domain q O) := by
    intro x hx
    refine ⟨mem_univ _,hDom ⟨hx.1,?_⟩⟩
    exact mem_ball_zero_iff.mpr ((norm_fst_le x.2).trans_lt (mem_ball_zero_iff.mp hx.2))
  refine ⟨⟨U,r,hr,hrle,hU,hKU,G ∘ a,H ∘ a,hG.comp ha.contDiffOn hm,hH.comp ha.contDiffOn hm,?_⟩⟩
  intro l hl z hz x hx σ hσ
  let S := (W.equation l hl).tube
  let χ := stripMap (W.equation l hl).features
  have hRead (w : Point) (hw : w ∈ S₀) (v : Fibre) (hv : v ∈ ball (0:Fibre) S.radius) :
      q (χ w,v) = J (S.tube (w,v)) :=
    (W.equation l hl).readout_tube w hw v (by rwa [← (W.equation l hl).tube_radius])
  have hzC := Ioo_subset_Icc_self hz
  have hI : Injective (vertical q (χ z,x)) :=
    W.coefficients.readout_injective_ball _ ((W.equation l hl).features_mem _) _
      (ball_subset_ball hrle hx)
  let p : Param := (τ+σ,R.c)
  have hTail : (data p).ExactOnStripData R.base (sourceTails (|τ| + 2)) :=
    compact_exact_local_tails R.forward R.reverse R.bf R.br τ
      (show p.1 ∈ Ioo (τ-1) (τ+1) from ⟨by dsimp [p]; linarith [hσ.1],by dsimp [p]; linarith [hσ.2]⟩) p.2
  have hCap (w : Point) (y : Target) :
      (data p).hamiltonian ((continuationBoundedLength (|τ| + 2) w.1, w.2), y) =
          (data p).hamiltonian (w, y) ∧
        (data p).complexStructure.tangentEndomorphism
          ((continuationBoundedLength (|τ| + 2) w.1, w.2), y) =
          (data p).complexStructure.tangentEndomorphism (w, y) :=
    (data p).coefficients_at_boundedLength
      (P := R.base) (Q := R.base) (R := |τ| + 2) (by positivity)
      ⟨fun s hs ↦ hTail.hamiltonian s (Or.inl hs),fun s hs ↦ hTail.complexStructure s (Or.inl hs)⟩
      ⟨fun s hs ↦ hTail.hamiltonian s (Or.inr hs),fun s hs ↦ hTail.complexStructure s (Or.inr hs)⟩ w y
  rw [(W.equation l hl).background_eq z hzC]
  exact parameterCoefficients_match_native q clock S (J) ρ hO (J).contMDiff hρ
    (fun y _ ↦ hiO (mem_range_self y)) hleft data χ (W.equation l hl).features_smooth
    W.coefficients.readout_smooth (|τ|+2) (read_clock W l hl) hRead p hCap hz
    (by rw [(W.equation l hl).tube_radius]; exact ball_subset_ball hrle hx) hI

end JainFirst.Unconditional.CompactEndCoverage
