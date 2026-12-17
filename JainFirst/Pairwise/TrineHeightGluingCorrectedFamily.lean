module

public import JainFirst.Pairwise.TrineHeightGluingCorrection

/-!
# Uniform weak gluing for original isolated pairs

An admissible weight interval and a positive exponential rate are fixed
before the compatible datum. For each regular datum and each original
isolated pair, the actual inverse, offset, and Newton constructions use
one common chart and one unchanged positive weight. Every sufficiently
long neck has a retained correction solving the original completed
equation, with the corresponding weak equation and exponential estimate.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Actual weak corrections of every original isolated pair at its
original regularity weight. All analytic inputs to Newton's theorem are
constructed. The interval and rate are chosen before the datum; the
source radius and error prefactor are chosen before the neck length. -/
theorem exists_trineHeight_family_uniform_isolatedPairWeakCorrection
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∃ rate > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input middle output : HamiltonianChord D globalTrine globalEquators)
        (q₀ : IsolatedStrip middle output) (q₁ : IsolatedStrip input middle),
        ∃ (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
          (S₀ : TrineHeightIsolatedPairSplice L R)
          (I : TrineHeightGluingInverseFamily L R S₀.chart S₀.planes),
          L.directional_radius = δ ∧ R.directional_radius = δ ∧
          ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
            Nonempty (TrineHeightGluingCorrectionData L R S₀.chart S₀.planes I rate K ρ ℓ) := by
  obtain ⟨κ,hκ,hInverse⟩ := exists_trineHeight_family_uniform_isolatedPairInverse ε hε hπ
  obtain ⟨rate,hRate,hOffset⟩ := exists_trineHeight_family_uniform_nonlinearTube_offsets ε hε hπ
  refine ⟨κ,hκ,rate,hRate,fun D hH hRound δ hδ hδκ hReg input middle output q₀ q₁ ↦ ?_⟩
  obtain ⟨L,R,S₀,hL,hR,⟨I⟩⟩ :=
    hInverse D hH hRound δ hδ hδκ hReg input middle output q₀ q₁
  obtain ⟨K,hK,hOffsets⟩ := hOffset D hH hRound input middle output
    L.representative R.representative L.transport R.transport δ hδ.le
    L.component R.component S₀.chart S₀.center_mem S₀.centered S₀.planes
    I.left_alignment I.right_alignment I.middle_data I.whole_data
    I.radius I.neighbourhood I.chart_radius I.radius_pos I.neighbourhood_open
    I.splice_smooth I.stationary_mem
    (fun q hq ↦ (I.finite_regular q hq 0 (mem_ball_self I.radius_pos)).2)
    (I.eventual_inverse.mono fun _ h ↦ h.1)
  obtain ⟨ρ,hρ,hCorrections⟩ :=
    TrineHeightGluingInverseFamily.exists_weakCorrections L R S₀.chart S₀.planes I
      hδ.le rate hRate K hOffsets
  exact ⟨L,R,S₀,I,hL,hR,K,hK,ρ,hρ,hCorrections⟩

end JainFirst.Pairwise.TrineAmbient
