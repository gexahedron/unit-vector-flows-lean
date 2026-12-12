module

public import JainFirst.Unconditional.FixedContinuationChain.CompactIdentityData
public import JainFirst.Unconditional.ContinuationActualIndex.CompactBranes
import all JainFirst.Floer.ContinuationCore

/-! At zero perturbation the actual autonomous state section reads the original strip residual on the entire smooth core. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain.Compact

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open scoped Matrix.Norms.Elementwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance compactStateAtZeroFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}



open Bundle CategoryTheory
open scoped TauCeti.ComplexManifold

local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "Brane" => BraneData (sphereProductModel D) (D → UnitSphere)

open JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.CrossBlock GraphTrace

open ContinuationData ContinuationEndJets ContinuationNearbyCoordinates
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationActualIndexAttachment

local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre (D → Vec3)
local notation "Feature" => ℝ × FeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance indexedOrdinaryCompactRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance indexedOrdinaryCompactRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance indexedOrdinaryCompactRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance indexedOrdinaryCompactRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance indexedOrdinaryCompactRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance indexedOrdinaryCompactContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] (D → Vec3)) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open NativeInterface RelativeIdentityRegularity
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000
local notation "LpTarget" => StripLp (E := Fibre) 4
local notation "μ" => volume.restrict Floer.openStrip

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  {L₀ L₁ : Set (D → UnitSphere)} {P : StripData (sphereProductForm D)}
  {i o : HamiltonianChord P L₀ L₁} {δ : ℝ}

def AutonomousAt (δ : ℝ) (u : Strip P i o) (k : ℤ) : Prop :=
  ∃ (Q : AdmissibleContinuationFamily (ContinuationData.ofStripData P) P P univ univ)
      (C : RetainedNativeChart (Z := Jet) Q δ (fun _ ↦ L₀) (fun _ ↦ L₁)
        (fun _ ↦ low) (fun _ ↦ high) i.val o.val),
    Q.data 0 = ContinuationData.ofStripData P ∧ C.centreParameter = 0 ∧ C.centre.map = u.map ∧
    HasIndex low high P P i.val o.val C.centre.map C.stateLinearization.index ∧
    (∀ x ∈ C.tube.core, (C.sectionMap (x,0) : ℝ × ℝ → Fibre) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • C.tube.frame x z (stripResidual P (C.tube.map x) z)) ∧
    (fderiv ℝ (fun x ↦ C.sectionMap (x,0)) 0).IsFredholm ∧
    (fderiv ℝ (fun x ↦ C.sectionMap (x,0)) 0).index = k ∧ k = C.stateLinearization.index

theorem autonomous_at
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hωD).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hωD).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    (hl : low.support = L₀) (hh : high.support = L₁)
    {gp gm : ℝ} (hp : AdmissibleWeight δ gp) (hm : AdmissibleWeight δ gm)
    (hSp : EndSpectralRealization P low high (chordFlow P 0) i gp)
    (hSm : EndSpectralRealization P low high (chordFlow P 0) o gm)
    (hEnd : EndpointEndJets P L₀ L₁ δ)
    (u : Strip P i o) : ∃ k, AutonomousAt low high δ u k := by
  obtain ⟨Q,hQ⟩ := identity_family P
  have he : ∃ v : ContinuationStrip (Q.data 0) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val,
      v.map = u.map := by
    rw [hQ]
    exact ⟨u.toContinuation,rfl⟩
  obtain ⟨v,hv⟩ := he
  have hj := identity_jets (input := i) (output := o) hEnd Q
  obtain ⟨C,hC,hU,hI⟩ := exists_braneCompactContinuation_indexChart low high hLow hHigh Q 0
    hl hh v hp hm hSp hSm (hj 0 v) hj
  refine ⟨C.stateLinearization.index,Q,C,hQ,hC,hU.trans hv,hI,?_,?_,?_,rfl⟩
  · intro x hx
    filter_upwards [C.physical_residual x hx 0] with z hz
    rw [hz,hQ,identity_residual]
  · rw [← hC,C.state_derivative.fderiv]
    exact C.state_fredholm
  · rw [← hC,C.state_derivative.fderiv]

theorem autonomous_member [Nonempty D]
    (u : Strip P i o) (hl : low.support = L₀) (hh : high.support = L₁)
    {k : ℤ} (hu : AutonomousAt low high δ u k) :
    Represents low high (endKey P o.val) (endKey P i.val)
      (signedSquareClass (stripLabels low.support high.support) false true u.map
        (fun s ↦ hl.symm ▸ u.atLower s) (fun s ↦ hh.symm ▸ u.atUpper s)) k := by
  obtain ⟨_,C,_,_,hm,hI,_,_,_,hk⟩ := hu
  rw [hm] at hI
  rw [hk]
  exact of_index low high P P i.val o.val u.map _ _ u.atOutput u.atInput hI

end JainFirst.Unconditional.FixedContinuationChain.Compact
