module

public import JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
public import JainFirst.NativeInterface.V2.HarmonicBlockAmbientTarget
public import JainFirst.NativeInterface.PolygonTubeResidual
public import JainFirst.Analysis.LocalHadamardFactor
import all JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
import all JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures

/-! The actual ambient residual formula, smooth frozen term, and exact displacement split. -/

open Function Manifold Matrix Metric Set TauCeti
open JainFirst.Analysis
open scoped ContDiff Manifold Matrix.Norms.Operator

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option JainFirst.Floer.V2.Label)

local notation "D" => Dart E
local notation "Pₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "S" => ((Fin (n-2) → ℝ) × ℂ)
local notation "Base" => (S × (Z × (Z × Z)))
local notation "Q" => (Base × Fibre)
local notation "Jet" => (Fibre × Fibre × Fibre)

variable (x₀ : Dart E → UnitSphere) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)} (P : O → O → StripData form) (X : Fin (n+1) → O)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)

/-- Keep only the value and displacement to evaluate the actual ambient tube. -/
def graphPolygonResidualTubeInput (q : Q) : Z × Fibre := (q.1.2.1,q.2)

theorem contDiff_graphPolygonResidualTubeInput :
    ContDiff ℝ ∞ (graphPolygonResidualTubeInput (E := E) (n := n)) := by
  change ContDiff ℝ ∞ (fun q : Q ↦ (q.1.2.1,q.2))
  fun_prop

/-- Joint domain of the actual source coefficients and tube frame. -/
def graphPolygonResidualCoefficientGuard : Set Q :=
  {q | q.1.1 ∈ harmonicBlockCoefficientGuard hn d₀ δ ∧
    graphPolygonResidualTubeInput q ∈ graphPolygonAmbientCoefficientGuard G φ labels x₀}

theorem isOpen_graphPolygonResidualCoefficientGuard :
    IsOpen (graphPolygonResidualCoefficientGuard G φ labels x₀ hn d₀ δ) :=
  ((isOpen_harmonicBlockCoefficientGuard hn d₀ δ).preimage (continuous_fst.comp continuous_fst)).inter
    ((isOpen_graphPolygonAmbientCoefficientGuard G φ labels x₀).preimage
      (contDiff_graphPolygonResidualTubeInput (E := E) (n := n)).continuous)

private def graphPolygonResidualTargetInput (q : Q) : S × Raw :=
  (q.1.1,graphPolygonTransportAmbient G φ labels x₀ (graphPolygonResidualTubeInput q))

private theorem contDiff_graphPolygonResidualTargetInput :
    ContDiff ℝ ∞ (graphPolygonResidualTargetInput G φ labels x₀) :=
  (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_graphPolygonTransportAmbient G φ labels x₀).comp
    (contDiff_graphPolygonResidualTubeInput (E := E) (n := n)))

local notation "T" => graphPolygonTransportAmbient G φ labels x₀
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels x₀ hn d₀ δ
local notation "rinput" => graphPolygonResidualTargetInput G φ labels x₀

private theorem graphPolygonResidualTargetInput_mapsTo :
    MapsTo (rinput) (Ω) (harmonicBlockCoefficientGuard hn d₀ δ ×ˢ (sphereProductAmbientOpen D : Set Raw)) :=
  fun _ h ↦ ⟨h.1,h.2.2⟩

private theorem contDiffOn_graphPolygonResidualPartner :
    ContDiffOn ℝ ∞ (fun q : Q ↦ harmonicTransportedPartner hn d₀ δ q.1.1) (Ω) := by
  intro q hq
  have hInput : ContDiffAt ℝ ∞ (fun a : Q ↦ a.1.1) q :=
    (contDiff_fst.comp contDiff_fst).contDiffAt
  exact ((harmonicTransportedPartner_contDiffAt hn d₀ δ (q := q.1.1) hq.1.1).comp q hInput).contDiffWithinAt

/-- The actual principal coefficient in the original source derivative slots. -/
def graphPolygonResidualPrincipal (q : Q) : Jet →L[ℝ] Fibre :=
  let a := graphPolygonResidualTubeInput q
  let R := graphPolygonAmbientRead G φ labels x₀ a
  let J' := harmonicBlockAmbientStructure D hn d₀ P X J hJ (rinput q)
  polygonTubePrincipal (harmonicTransportedPartner hn d₀ δ q.1.1)
    (R.comp (J'.comp (fiberDerivative (T) a)))

/-- The actual reference-derivative and Hamiltonian term with displacement held fixed. -/
def graphPolygonResidualFrozen (q : Q) : Fibre :=
  let a := graphPolygonResidualTubeInput q
  let H := graphPolygonAmbientHorizontal G φ labels x₀ a
  let R := graphPolygonAmbientRead G φ labels x₀ a
  let b := harmonicTransportedPartner hn d₀ δ q.1.1
  let J' := harmonicBlockAmbientStructure D hn d₀ P X J hJ (rinput q)
  let X₁ := harmonicBlockAmbientHamiltonian D hn d₀ δ P X false (rinput q)
  let X₂ := harmonicBlockAmbientHamiltonian D hn d₀ δ P X true (rinput q)
  R ((b.1 • H q.1.2.2.1 + b.2 • H q.1.2.2.2 - X₂) - J' (H q.1.2.2.1 - X₁))

theorem contDiffOn_graphPolygonResidualFrozen :
    ContDiffOn ℝ ∞ (graphPolygonResidualFrozen G φ labels x₀ hn d₀ δ P X J hJ) (Ω) := by
  let read := graphPolygonResidualTubeInput (E := E) (n := n)
  have hRead : ContDiffOn ℝ ∞ read (Ω) := (contDiff_graphPolygonResidualTubeInput (E := E) (n := n)).contDiffOn
  have hMaps : MapsTo read (Ω) (graphPolygonAmbientCoefficientGuard G φ labels x₀) := fun _ h ↦ h.2
  have hR := (contDiffOn_graphPolygonAmbientRead G φ labels x₀).comp hRead hMaps
  have hH := (contDiff_graphPolygonAmbientHorizontal G φ labels x₀).comp_contDiffOn hRead
  have hr := (contDiff_graphPolygonResidualTargetInput G φ labels x₀).contDiffOn (s := Ω)
  have hMaps' := graphPolygonResidualTargetInput_mapsTo G φ labels x₀ hn d₀ δ
  have hJ' := (harmonicBlockAmbientStructure_contDiffOn D hn d₀ δ P X J hJ).comp hr hMaps'
  have hX₁ := (harmonicBlockAmbientHamiltonian_contDiffOn D hn d₀ δ P X J hJ false).comp hr hMaps'
  have hX₂ := (harmonicBlockAmbientHamiltonian_contDiffOn D hn d₀ δ P X J hJ true).comp hr hMaps'
  have h₁ : ContDiffOn ℝ ∞ (fun q : Q ↦ q.1.2.2.1) (Ω) := by fun_prop
  have h₂ : ContDiffOn ℝ ∞ (fun q : Q ↦ q.1.2.2.2) (Ω) := by fun_prop
  have hb := contDiffOn_graphPolygonResidualPartner G φ labels x₀ hn d₀ δ
  exact hR.clm_apply (((hb.fst.smul (hH.clm_apply h₁)).add (hb.snd.smul (hH.clm_apply h₂))).sub hX₂
    |>.sub (hJ'.clm_apply ((hH.clm_apply h₁).sub hX₁)))

local notation "Frozen" => graphPolygonResidualFrozen G φ labels x₀ hn d₀ δ P X J hJ
local notation "Principal" => graphPolygonResidualPrincipal G φ labels x₀ hn d₀ δ P X J hJ

/-- The finite linear coefficient multiplying all three original weighted jet slots. -/
def graphPolygonResidualLinearCoefficient (q : Q) : Jet →L[ℝ] Fibre :=
  (Principal) q + (fiberHadamardFactor (Frozen) q).comp (ContinuousLinearMap.fst ℝ Fibre (Fibre × Fibre))

/-- The compact-window coefficient is the actual frozen residual at zero displacement. -/
def graphPolygonResidualWindowCoefficient (q : Q) : ℝ →L[ℝ] Fibre :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ((Frozen) (q.1,0))

theorem graphPolygonResidualCoefficients_apply {U : Set Base} {r : ℝ}
    (hr : 0 < r) (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω)) {q : Q}
    (hq : q ∈ U ×ˢ ball 0 r) (v₁ v₂ : Fibre) :
    graphPolygonResidualLinearCoefficient G φ labels x₀ hn d₀ δ P X J hJ q (q.2,v₁,v₂) +
        graphPolygonResidualWindowCoefficient G φ labels x₀ hn d₀ δ P X J hJ q 1 =
      (Principal) q (q.2,v₁,v₂) + (Frozen) q := by
  have hF := (contDiffOn_graphPolygonResidualFrozen G φ labels x₀ hn d₀ δ P X J hJ).mono hGuard
  have hB := sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball (0 : Fibre) r)
    (mem_ball_self hr) hF hq.1 hq.2
  change (Frozen) q - (Frozen) (q.1,0) = fiberHadamardFactor (Frozen) q q.2 at hB
  simp only [graphPolygonResidualLinearCoefficient,graphPolygonResidualWindowCoefficient,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
  rw [← hB]
  abel

end JainFirst.NativeInterface.V2
