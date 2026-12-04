module

public import JainFirst.Pairwise.TrineHeightGluingParameterReadout
public import JainFirst.Pairwise.TrineSpatialGluingParameterOffset
public import JainFirst.Pairwise.TrineSpatialGluingOffsetReadout
import all JainFirst.Pairwise.TrineHeightGluingInverse
import all JainFirst.Pairwise.TrineHeightGluingNonlinearTube

/-!
# Continuous original weighted offsets for the retained gluing family

The actual zero-displacement residual vanishes outside the fixed neck.
The continuous coefficient readout consequently gives a continuous
family in the original weighted `L⁴` target. This identifies the offset
with any existing representative of the physical weighted residual.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Target" => StripLp (E := Fibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background

/-- A canonical realization of the retained physical offset in the
original weighted target. -/
def TrineHeightGluingInverseFamily.parameterOffset (ℓ : ℝ) : Target :=
  let f : Point →ᵇ Fibre :=
    TrineHeightGluingInverseFamily.parameterResidual L R ψ B I ℓ (0 : Point →ᵇ Fibre)
  spatialGluingParameterOffsetMap (E := Fibre) δ f

attribute [local irreducible]
  TrineHeightGluingInverseFamily.parameterResidual
  trineSpatialGluingWholeBackground
  trineHeightGluingParameterBackground
  trineSpatialGluingParameterWholeBackground
  spatialGluingParameterClosedTranslate

/-- On a produced ray the original exponentially weighted residual is
a continuous target-valued family. Its identification is almost
everywhere equality in the original strip measure. -/
theorem TrineHeightGluingInverseFamily.exists_parameterOffset_ray
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ ℓ₀ : ℝ, ContinuousOn (I.parameterOffset L R ψ B) (Ici ℓ₀) ∧
      ∀ ℓ ≥ ℓ₀,
        (I.parameterOffset L R ψ B ℓ : Point → Fibre) =ᵐ[μ]
          (fun z ↦ Real.exp (δ * |z.1|) • F (background ℓ z, 0)) := by
  obtain ⟨a, _, hR, hRead⟩ := I.exists_parameterReadout_ray L R ψ B ε hε hπ hH hRound
  obtain ⟨b, hb⟩ := eventually_atTop.1 I.eventual_inverse
  have hr : 0 < 2 * I.whole_data.radius := mul_pos (by norm_num) I.whole_data.radius_pos
  have hZero : (0 : Point →ᵇ Fibre) ∈ ball 0 (2 * I.whole_data.radius) := mem_ball_self hr
  have hR₀ : ContinuousOn (fun ℓ : ℝ ↦ I.parameterResidual L R ψ B ℓ 0) (Ici a) :=
    hR.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h ↦ ⟨h, hZero⟩)
  have hC : ContinuousOn (I.parameterOffset L R ψ B) (Ici a) :=
    (spatialGluingParameterOffsetMap (E := Fibre) δ).continuous.comp_continuousOn hR₀
  refine ⟨max a b, hC.mono (Ici_subset_Ici.mpr (le_max_left _ _)), ?_⟩
  intro ℓ hℓ
  have hA : a ≤ ℓ := (le_max_left _ _).trans hℓ
  have hB : b ≤ ℓ := (le_max_right _ _).trans hℓ
  obtain ⟨Z⟩ := (hb ℓ hB).1
  have hRead₀ (z : Point) (hz : z ∈ Floer.closedStrip) :
      I.parameterResidual L R ψ B ℓ 0 z = F (background ℓ z, 0) := by
    have h := (hRead ℓ hA 0 (by simpa only [norm_zero] using hr) z hz).2
    simpa only [FunLike.coe_zero, Pi.zero_apply] using h
  have hSupport : ∀ z ∈ Floer.openStrip, z ∉ chordPreglueWindow →
      I.parameterResidual L R ψ B ℓ 0 z = 0 := by
    intro z hz hOuter
    rw [hRead₀ z (Ioo_subset_Icc_self hz),
      (Z.coefficients_exact z hz 0 (mem_ball_self Z.tube.radius_pos)).2]
    exact trineSpatial_pairZeroth_zero_off_neck Z.tube D L.representative R.representative ψ ℓ
      Z.map_zero hz hOuter
  have hExact := spatialGluingParameterOffsetMap_ae_of_support (E := Fibre) δ
    (I.parameterResidual L R ψ B ℓ 0) hSupport
  filter_upwards [hExact, Floer.openStrip_ae] with z hz hzS
  exact hz.trans (congrArg (fun w : Fibre ↦ Real.exp (δ * |z.1|) • w)
    (hRead₀ z (Ioo_subset_Icc_self hzS)))

/-- Any previously selected target representative of the same physical
offset is the canonical parameter offset. -/
theorem TrineHeightGluingInverseFamily.parameterOffset_eq_of_ae
    (ℓ : ℝ)
    (hℓ : (I.parameterOffset L R ψ B ℓ : Point → Fibre) =ᵐ[μ]
      (fun z ↦ Real.exp (δ * |z.1|) • F (background ℓ z, 0)))
    (e : Target)
    (he : (e : Point → Fibre) =ᵐ[μ]
      (fun z ↦ Real.exp (δ * |z.1|) • F (background ℓ z, 0))) :
    I.parameterOffset L R ψ B ℓ = e :=
  Lp.ext (hℓ.trans he.symm)

end JainFirst.Pairwise.TrineAmbient
