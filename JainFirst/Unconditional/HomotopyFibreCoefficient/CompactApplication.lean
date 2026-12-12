module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.CompactProfiles
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Ambient

/-!
# Uniform first-jet matrix for a selected compact relative family

Use the original fixed-boundary tube, inclusion and ambient normalization.
The whole family of source origins is tested with the same pair of
selected comparison members. The derivative includes the real increment.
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

open NativeRelativeContinuation

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => Dart Edge → EuclideanSpace ℝ (Fin 2)
local notation "Param" => ℝ × HilbertParameters

variable {X A : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {Dminus Dmiddle : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) Dminus Dmiddle)
  (Qr : CompactContinuationFamily (E := Edge) Dmiddle Dminus) (bf br : HilbertParameters)

local notation "dataAt" => (fun p : Param ↦
  selectedCompactRelativeData Qf Qr bf br (Prod.fst p) (Prod.snd p))

/-- Uniform in every original neck and all admissible bounded jets.
The coordinate origin in the source is s. The clock gives the local
source coordinates there, with longitudinal value zero. -/
theorem compact_fibre_coefficient
    (i : Target → A) (normalize : A → Target) {O : Set A}
    (hO : IsOpen O) (hi : ContMDiff Model 𝓘(ℝ, A) ∞ i)
    (hN : ContMDiffOn 𝓘(ℝ, A) Model ∞ normalize O)
    (readout : X × Fibre → A) (hr : ContDiff ℝ ∞ readout)
    (clock : X → Point) (hc : ContDiff ℝ ∞ clock)
    {jets : Set (Jet(X))} (hK : IsCompact jets)
    (h0 : ∀ k ∈ jets, (clock k.1).1 = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hD : jets ×ˢ ball (0 : Fibre) ρ ⊆ domain readout O)
    (c : HilbertParameters) :
    let q := fun p : Par(HilbertParameters) × (X × Fibre) ↦ readout p.2
    let J := parameterAmbientStructure i normalize dataAt
    let XH := parameterAmbientHamiltonian i normalize dataAt
    let B := jetMatrix q clock J XH
    ∃ r : ℝ, 0 < r ∧ r < ρ ∧ r < 1 ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ T : ℝ, 0 ≤ T → ∀ s : ℝ, ∀ k ∈ jets,
      ∀ v ∈ closedBall (0 : Fibre × ℝ) r, ∀ w ∈ closedBall (0 : Fibre × ℝ) r,
        ‖B T s c k v - B T s c k w‖ ≤ L * ‖v-w‖ := by
  intro q J XH B
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O) :=
    contDiffOn_parameterAmbientStructure i normalize dataAt hO hi hN
      (selectedCompactRelativeData_jointSmooth_structure Qf Qr bf br)
  have hXH : ContDiffOn ℝ ∞ XH (univ ×ˢ O) :=
    contDiffOn_parameterAmbientHamiltonian i normalize dataAt
      (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate hi hN
      (selectedCompactRelativeData_jointSmooth_hamiltonian Qf Qr bf br)
  have hq : ContDiff ℝ ∞ q := hr.comp contDiff_snd
  have hu (p : Par(HilbertParameters)) (v : Jet(X) × Fibre)
      (hv : v ∈ domain readout O) : (p,v) ∈ jointDomain q O := by
    rw [mem_jointDomain_iff _ hq]
    exact hv
  refine uniform_symbols q clock J XH hq hc hJ hXH
    (isOpen_domain readout hr hO) hu hK hρ hD c ?_
  intro T s S z h k hk σ hσ
  refine ⟨fun _ ↦ Filter.EventuallyEq.rfl,?_⟩
  let p : Par(HilbertParameters) := (s,T,T+σ,c)
  let p' : Par(HilbertParameters) := (z,S,S+σ,Real.exp (S-T) • c)
  have agree : AgreesAt (dataAt p.2.2) (dataAt p'.2.2)
      (p.1+(clock k.1).1,(clock k.1).2) (p'.1+(clock k.1).1,(clock k.1).2) := by
    rw [h0 k hk,add_zero,add_zero]
    exact h.compact_data Qf Qr bf br hσ c (clock k.1).2
  exact ambient_eq i normalize dataAt (p := p) (p' := p') (w := clock k.1)
    agree.2 agree.1

end JainFirst.Unconditional.HomotopyFibreCoefficient
