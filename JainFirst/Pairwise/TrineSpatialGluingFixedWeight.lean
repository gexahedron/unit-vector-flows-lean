module

public import JainFirst.Pairwise.TrineSpatialGluingFixedWeightCoefficients
public import JainFirst.Pairwise.TrineSpatialGluingFixedWeightModel
public import JainFirst.Pairwise.TrineSpatialHeightFamilyWeight
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.NativeInterface.V2.Application

/-!
# Actual directional inverses at the original regularity weight

The four physical first-height endpoint models choose the spectral
interval before the compatible datum. The actual projection parametrix
and actual Hamiltonian height gauge prove Fredholmness throughout this
interval. Regularity in any original positive weight below its endpoint
then gives bounded right inverses for all directional shifts up to and
including that same weight.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ μ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A spectral interval chosen before the datum supports the actual
physical directional operators. The coefficient symbol is selected once
before both the directional parameter and the regularity weight. Every
original regularity weight below the fixed spectral endpoint supplies
bounded right inverses throughout its closed directional interval. -/
theorem exists_trineSpatial_heightFamily_fixedWeight_directional_rightInverse
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output)
      (T : StripProductTransport (trineSpatialIndexedMap u.map)),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) →
      let P := trineSpatialPlanes u.map T (trineSpatialStripEdges u)
      let C := trineSpatialResidualLinearCoefficients u.map D
      let b₀ := trineSpatialResidualJetAt u.map T
      ∃ M : Symbol,
        (∀ᵐ z ∂μ, ∀ q : Fibre × Fibre × Fibre,
          M z q = q.2.1 + (C (b₀ z)).1 q.2.2 + (C (b₀ z)).2 q.1) ∧
        (∀ a : ℝ, |a| < κ →
          (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsFredholm) ∧
        ∀ δ : ℝ, 0 < δ → δ < κ → TrineSpatialRegularity u T δ →
          ∀ a : ℝ, |a| ≤ δ →
            ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 P 4,
              (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).comp Q =
                ContinuousLinearMap.id ℝ _ := by
  obtain ⟨κ, hκ, hGap⟩ := exists_trineSpatial_heightFamily_uniformEndGap ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  refine ⟨κ, hκ, fun D hH hRound input output u T hCert ↦ ?_⟩
  have hDecayU := hDecay D hH hRound input output u _ hg hg'
  let k := trineHeightEndLabels ε hε hπ hH input output
  have ha := trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨R⟩ := exists_trineSpatial_heightReadout u T ε hH k ha hRound hCert hg hDecayU
  obtain ⟨hTrans, hEndInv⟩ := hGap D hH input output u T k ha R
  have hRnd (out : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (w : TangentSpace I₃ (globalArcEndPoint (k out).1 (k out).2)) :
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint (k out).1 (k out).2) w =
        triangleProductStructure (globalArcEndPoint (k out).1 (k out).2) w := by
    obtain ⟨_, _, hp, hJ⟩ := hRound (k out)
    exact hJ t (Ioo_subset_Icc_self ht) _ hp w
  obtain ⟨M, hM, hGauge⟩ := exists_trineSpatial_heightCoefficient_directionalGauge u T
    ε hH hCert hg hDecayU k ha hRnd R.frame R.smooth R.complex R.plateau
  have hFred (a : ℝ) (hα : |a| < κ) :
      (stripJetOperator 0 (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4
        (stripDirectionalSymbol M a)).IsFredholm := by
    apply (hGauge a ?_).1
    apply trineSpatial_heightModel_directional_fredholm u T k R hCert hg hDecayU ha hTrans a
    intro out
    exact ⟨hEndInv out |a| (by simpa only [abs_abs] using hα),
      hEndInv out (-|a|) (by simpa only [abs_neg, abs_abs] using hα)⟩
  refine ⟨M, hM, hFred, fun δ hδ hδκ hReg a haδ ↦ ?_⟩
  have hOnto := trineSpatial_heightCoefficient_surjective u T hCert hg hDecayU
    (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha hδ hReg M hM
  have hPrincipal : ∀ᵐ z ∂μ, ∀ v : Fibre, M z (0, v, 0) = v := by
    filter_upwards [hM] with z hz
    intro v
    simpa only [map_zero, add_zero] using hz (0, v, 0)
  exact exists_stripDirectional_rightInverse δ a haδ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4 (by norm_num)
    M hPrincipal (hFred a (haδ.trans_lt hδκ)) hOnto

end JainFirst.Pairwise.TrineAmbient
