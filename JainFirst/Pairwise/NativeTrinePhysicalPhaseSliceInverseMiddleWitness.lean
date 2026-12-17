module

public import JainFirst.Pairwise.TrineHeightGluingCorrectedFamily
public import JainFirst.Pairwise.TrineHeightGluingLocalModels
import all JainFirst.Pairwise.TrineHeightGluingLocalModels

/-! The exact original selector, with its already used stationary middle
isomorphism preserved instead of projected out of the selected branch. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "Y" => StripLp (E := Fibre) 4
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- This is the stationary *smooth-weight* local operator in the same
coordinate carry as the actual fixed-weight inverse, not its frozen end
or the unweighted model. -/
def RetainedTrineMiddleInvertible {D : StripData trineProductForm}
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
    (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
    (S : TrineHeightIsolatedPairSplice L R) : Prop :=
  (stripJetOperator 0 (trineHeightGluingLocalPlanes L R S.planes 1) 4
    (trineHeightGluingLocalCoefficients L R S.chart 1)).IsInvertible

/-- This is the stationary portion of the original before-datum cap
certificate, as retained in the producer. It is not a condition on an
individual inverse or on a selected branch. -/
def OriginalTrineMiddleCap (ε κ : ℝ) : Prop :=
  ∀ (D : StripData trineProductForm),
    (∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p) →
    ∀ (input middle output : HamiltonianChord D globalTrine globalEquators)
      (q₀ : IsolatedStrip middle output) (q₁ : IsolatedStrip input middle)
      (δ : ℝ), |δ| < κ →
      ∀ (L : TrineHeightIsolatedGluingData q₀ δ)
        (R : TrineHeightIsolatedGluingData q₁ δ)
        (S : TrineHeightIsolatedPairSplice L R), RetainedTrineMiddleInvertible L R S

/-- The actual cap witness from the original min selector is available
before the datum. The positive weight and its comparison with this
same cap then pass unchanged through every original branch selection. -/
theorem exists_trineOriginalMiddleCap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), OriginalTrineMiddleCap ε κ := by
  obtain ⟨κ,hκ,hI⟩ := exists_trineHeight_family_uniform_stationaryNeck_isInvertible ε hε hπ
  exact ⟨κ,hκ,fun D hH _ m _ _ _ δ hδ L R S ↦
    hI D hH m S.chart S.center_mem S.centered S.normalized
      S.planes S.lower S.upper δ hδ⟩

theorem OriginalTrineMiddleCap.mono {ε κ κ' : ℝ}
    (h : OriginalTrineMiddleCap ε κ) (hκ : κ' ≤ κ) :
    OriginalTrineMiddleCap ε κ' :=
  fun D hH i m o q₀ q₁ δ hδ L R S ↦ h D hH i m o q₀ q₁ δ (hδ.trans_le hκ) L R S

/-- Preserve the middle isomorphism through the original inverse and
correction producer, with the original `min κ₀ κ₁` selector exactly as
in `exists_trineHeight_family_uniform_isolatedPairLocalModels`.
The original pair, chart and tube are selected only once. -/
theorem exists_trineHeight_family_uniform_isolatedPairWeakCorrection_withMiddle
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), OriginalTrineMiddleCap ε κ ∧
      ∃ rate > (0 : ℝ), ∀ (D : StripData trineProductForm)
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
          RetainedTrineMiddleInvertible L R S₀ ∧
          ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
            Nonempty (TrineHeightGluingCorrectionData L R S₀.chart S₀.planes I rate K ρ ℓ) := by
  obtain ⟨κ₀,hκ₀,hPair⟩ := exists_trineHeight_family_uniform_isolatedPairSplice_fixedWeight ε hε hπ
  obtain ⟨κ₁,hκ₁,hMiddle⟩ := exists_trineHeight_family_uniform_stationaryNeck_isInvertible ε hε hπ
  obtain ⟨rate,hRate,hOffset⟩ := exists_trineHeight_family_uniform_nonlinearTube_offsets ε hε hπ
  have hOriginal : OriginalTrineMiddleCap ε κ₁ :=
    fun D hH _ m _ _ _ δ hδ L R S ↦ hMiddle D hH m S.chart S.center_mem S.centered S.normalized
      S.planes S.lower S.upper δ hδ
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, hOriginal.mono (min_le_right _ _), rate, hRate,
    fun D hH hRound δ hδ hδκ hReg input middle output q₀ q₁ ↦ ?_⟩
  obtain ⟨L, R, hL, hR, ⟨S₀⟩⟩ := hPair D hH hRound δ hδ
    (hδκ.trans_le (min_le_left _ _)) hReg input middle output q₀ q₁
  have hLδ : |-δ| ≤ L.directional_radius := by simp [hL, abs_of_nonneg hδ.le]
  have hRδ : |δ| ≤ R.directional_radius := by simp [hR, abs_of_nonneg hδ.le]
  obtain ⟨_,QL,hQL⟩ := L.directional_inverse (-δ) hLδ
  obtain ⟨_,QR,hQR⟩ := R.directional_inverse δ hRδ
  have hδ₁ : δ < κ₁ := hδκ.trans_le (min_le_right κ₀ κ₁)
  have hδabs : |δ| < κ₁ := by simpa only [abs_of_pos hδ] using hδ₁
  have hQM : (stripJetOperator 0 (trineHeightGluingLocalPlanes L R S₀.planes 1) 4
      (trineHeightGluingLocalCoefficients L R S₀.chart 1)).IsInvertible :=
    hMiddle D hH middle S₀.chart S₀.center_mem S₀.centered S₀.normalized
      S₀.planes S₀.lower S₀.upper δ hδabs
  have hModels (i : Fin 3) :
      ∃ Q : Y →L[ℝ] StripW1p 0 (trineHeightGluingLocalPlanes L R S₀.planes i) 4,
        (stripJetOperator 0 (trineHeightGluingLocalPlanes L R S₀.planes i) 4
          (trineHeightGluingLocalCoefficients L R S₀.chart i)).comp Q =
            ContinuousLinearMap.id ℝ Y := by
    fin_cases i
    · exact ⟨QL,hQL⟩
    · exact ⟨_,hQM.self_comp_inverse⟩
    · exact ⟨QR,hQR⟩
  choose Q₀ hQ₀ using hModels
  obtain ⟨I⟩ := exists_trineHeight_actual_gluingInverseFamily L R S₀.chart S₀.planes
    ε hε hπ hH hRound hδ.le S₀.center_mem S₀.centered S₀.normalized S₀.lower S₀.upper Q₀ hQ₀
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
  exact ⟨L,R,S₀,I,hL,hR,hQM,K,hK,ρ,hρ,hCorrections⟩

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
