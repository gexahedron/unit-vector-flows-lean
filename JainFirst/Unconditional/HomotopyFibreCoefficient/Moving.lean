module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Ambient
public import JainFirst.Unconditional.HomotopyFibreCoefficient.MovingReadout

/-!
# Uniform first-jet matrix for the moving relative family

The centre and frame jets vary in an arbitrary compact part of the
original readout domain. The local longitudinal source coordinate is
zero at the point of evaluation. Its origin s ranges over the real line.
All finite necks use the same selected families, weight and parameters.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

open JainFirst.Pairwise JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
  NativeRelativeContinuationSection NativeRelativeContinuationSection.Coefficients
  NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))
local notation "Par(" C ")" => (ℝ × ℝ × (ℝ × C))
local notation "Pos(" F "," C ")" => (ℝ × ℝ × C × Jet(F))

open NativeRelativeContinuationMoving NativeRelativeContinuationMoving.Readout

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Λ" => HilbertParameters
local notation "Pair" => (HilbertParameters × HilbertParameters)
local notation "Parameter" => ℝ × (Λ × Λ)

variable {Index : Type} [Fintype Index]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion Index

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (clock : X → Point) (readout : X × ((ℂ × (R² × R²)) × (Index → R²)) →
    ((ℂ × (Vec3 × Vec3)) × (Index → Vec3)))
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel Index))
    (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  (hform : form.IsNondegenerate)
  {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)

local notation "motion" => shearReadout W (movingTime forward clock) readout
local notation "dataAt" => (fun p : Parameter ↦
  translatedData Kplus Kminus bplus bminus (Prod.fst p) (Prod.snd p))
local notation "structureAt" => Coefficients.parameterAmbientStructure incl fullAmbientNormalize dataAt
local notation "fieldAt" => Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize dataAt
local notation "B" => jetMatrix motion clock structureAt fieldAt

include hform in
/-- Uniform in the entire source, the original finite neck, and every
admissible background jet. The increment is part of the displacement,
including for a nonzero centre residual. Set it to zero for composition. -/
theorem moving_fibre_coefficient
    (hr : ContDiff ℝ ∞ readout) (hc : ContDiff ℝ ∞ clock)
    {jets : Set (Jet(X))} (hK : IsCompact jets)
    (h0 : ∀ k ∈ jets, (clock k.1).1 = 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hD : jets ×ˢ ball (0 : Fibre) ρ ⊆ domain readout (ambientSphereOpen (D := Index)))
    (c : HilbertParameters × HilbertParameters) :
    ∃ r : ℝ, 0 < r ∧ r < ρ ∧ r < 1 ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ T : ℝ, 0 ≤ T → ∀ s : ℝ, ∀ k ∈ jets,
      ∀ v ∈ closedBall (0 : Fibre × ℝ) r, ∀ w ∈ closedBall (0 : Fibre × ℝ) r,
        ‖B T s c k v - B T s c k w‖ ≤ L * ‖v-w‖ := by
  let D : Parameter → ContinuationData form := dataAt
  let J := Coefficients.parameterAmbientStructure incl fullAmbientNormalize D
  let XH := Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize D
  have hJs : ContMDiff ((𝓘(ℝ, Parameter).prod 𝓘(ℝ, Point)).prod Model)
      (ModelWithCorners.prod Model 𝓘(ℝ, Fibre →L[ℝ] Fibre)) ∞
      (fun p : (Parameter × Point) × Target ↦ Bundle.TotalSpace.mk' (Fibre →L[ℝ] Fibre)
        (E := fun x : Target ↦ TangentSpace Model x →L[ℝ] TangentSpace Model x) p.2
        ((D p.1.1).complexStructure.tangentEndomorphism (p.1.2, p.2))) :=
    (ContinuationData.ofStripData A).complexStructure.contMDiff_tangentEndomorphism.comp
      (contMDiff_fst.snd.prodMk contMDiff_snd)
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ambientSphereOpen (D := Index)) :=
    Coefficients.contDiffOn_parameterAmbientStructure incl fullAmbientNormalize D
      isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize hJs
  have hXH : ContDiffOn ℝ ∞ XH (univ ×ˢ ambientSphereOpen (D := Index)) :=
    Coefficients.contDiffOn_parameterAmbientHamiltonian incl fullAmbientNormalize D
      hform (incl).contMDiff contMDiffOn_fullAmbientNormalize
      (translatedData_jointSmooth_hamiltonian Kplus Kminus bplus bminus)
  have ht := smooth_movingTime forward clock hc
  have hq : ContDiff ℝ ∞ motion := contDiff_shearReadout W ht hr
  have hu (p : Par(Pair)) (v : Jet(X) × Fibre)
      (hv : v ∈ domain readout (ambientSphereOpen (D := Index))) :
      (p,v) ∈ jointDomain motion (ambientSphereOpen (D := Index)) := by
    rw [mem_jointDomain_iff _ hq,domain_shearReadout_eq W ht hr]
    exact hv
  refine uniform_symbols motion clock J XH hq hc hJ hXH
    (isOpen_domain readout hr isOpen_ambientSphereOpen) hu hK hρ hD c ?_
  intro T s S z h k hk σ hσ
  refine ⟨moving_readout_germ W forward clock readout hc h hσ c _ (h0 k hk),?_⟩
  let p : Par(Pair) := (s,T,T+σ,c)
  let p' : Par(Pair) := (z,S,S+σ,Real.exp (S-T) • c)
  apply ambient_eq incl fullAmbientNormalize D (p := p) (p' := p') (w := clock k.1)
  · intro y
    simp only [D,p,p',translatedData,data_structure]
  · have hd : (clock k.1).1 ∈ Icc (-1 : ℝ) 1 := by rw [h0 k hk]; constructor <;> norm_num
    exact h.moving_hamiltonian Kplus Kminus bplus bminus hd hσ c (clock k.1).2

end JainFirst.Unconditional.HomotopyFibreCoefficient
