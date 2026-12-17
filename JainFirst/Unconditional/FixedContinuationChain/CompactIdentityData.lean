module

public import JainFirst.Unconditional.FixedContinuationChain.CompactActualK
public import JainFirst.Unconditional.ContinuationData.CompactPairs
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetSelectedEnds
public import JainFirst.Unconditional.ContinuationChordEnds.Families
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-! Realize the ordinary strip equation as the zero member of a compact comparison family, keeping the original chord data. -/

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
local instance compactIdentityDataFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

private theorem equal_data (d e : ContinuationData ωD) (hh : d.hamiltonian = e.hamiltonian)
    (hj : d.complexStructure = e.complexStructure) : d = e := by
  cases d
  cases e
  cases hh
  cases hj
  rfl

theorem identity_family (A : StripData ωD) :
    ∃ Q : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A univ univ,
      Q.data 0 = ContinuationData.ofStripData A := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  have : IsManifold Iₛ ∞ Target :=
    TauCeti.instIsManifoldPi («I» := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)
  obtain ⟨fam⟩ := exists_admissibleContinuationFamily
    (hω := (hωD).isNondegenerate)
    (ι := sphereProductInclusion D)
    (normalize := sphereProductNormalize D)
    («U» := (sphereProductAmbientOpen D : Set (D → Vec3)))
    (hU := (sphereProductAmbientOpen D).isOpen)
    (hι := sphereProductInclusion_contMDiff D)
    (hN := contMDiffOn_sphereProductNormalize D)
    (hdom := fun x _ ↦ sphereProductInclusion_mem_ambientOpen D x)
    (hleft := sphereProductNormalize_inclusion D)
    (D₀ := ContinuationData.ofStripData A)
    (P_minus := A) (P_plus := A)
    (hNeg := ContinuationChordEnds.ofStripData_exactOnStripData A _)
    (hPos := ContinuationChordEnds.ofStripData_exactOnStripData A _)
    (O_target := univ) (K_target := univ)
    (hO := isOpen_univ) (hK := isCompact_univ) (hOK := subset_rfl)
    (χ_target := fun _ ↦ 1) (hχT := contMDiff_const)
    (hχT_supp := Function.support_const one_ne_zero)
  refine ⟨fam,equal_data _ _ ?_ (fam.sameComplexStructure 0)⟩
  rw [fam.data_def]
  apply ContMDiffMap.ext
  rintro ⟨z,x⟩
  rw [ContinuationData.perturbHamiltonian_apply,fam.perturbation_zero,smul_zero,sub_zero]

theorem identity_jets {A : StripData ωD}
    {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
    (hEndpoint : EndpointEndJets A L₀ L₁ δ)
    (Q : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A univ univ)
    (a : HilbertParameters)
    (u : ContinuationStrip (Q.data a) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val) :
    ContinuationStripFullEndJets u δ :=
  fullEndJets_of_endpointSuppliers (sm := 0) (sp := 1) (input := input) (output := output)
    hEndpoint hEndpoint (Q.exact_negative a) (Q.exact_positive a)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u

end JainFirst.Unconditional.FixedContinuationChain.Compact
