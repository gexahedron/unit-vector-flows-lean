module

public import JainFirst.Pairwise.TrineHeightGluingComponents
public import JainFirst.Pairwise.TrineSpatialGluingDirectional
public import JainFirst.Pairwise.TrineHeightFamilyIsolatedEnergy
import all JainFirst.Native.StripAnalysis.StripDirectionalGauge
import all JainFirst.NativeInterface.V2.Application

/-!
# Gluing input from the entire original isolated strip carrier

At one weight interval chosen before the datum, every original isolated
orbit of an off-center regular datum has a certified representative with
its physical phase-normalized component inverse and a positive interval
of actual directional inverses. The representative and energy are those
of the original quotient point. No index, end decay, kernel statement or
operator inverse is imposed on the isolated orbit.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ μ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected regularity hypothesis on actual nonstationary strips
supplies the component data for every original isolated orbit, at that
same weight and with no energy cutoff. The directional interval is chosen
after the representative and is bounded above by the original weight. -/
theorem exists_trineHeight_family_uniform_isolatedGluingRepresentative
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (q : IsolatedStrip input output),
        ∃ (u : Strip D input output) (hu : u.Nonstationary)
          (T : StripProductTransport (trineSpatialIndexedMap u.map)),
          stripPoint D input output ⟨u, hu⟩ = q.val ∧ u.energy = q.val.energy ∧
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex u T δ 1 ∧
          Nonempty (TrineSpatialGluingComponent u T δ) ∧
          ∃ (M : Symbol) (ρ : ℝ), 0 < ρ ∧ ρ ≤ δ ∧
            (∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
              M z j = j.2.1 +
                (trineSpatialResidualLinearCoefficients u.map D
                  (trineSpatialResidualJetAt u.map T z)).1 j.2.2 +
                (trineSpatialResidualLinearCoefficients u.map D
                  (trineSpatialResidualJetAt u.map T z)).2 j.1) ∧
            ∀ a : ℝ, |a| ≤ ρ →
              (stripJetOperator 0 (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4
                (stripDirectionalSymbol M a)).IsFredholm ∧
              ∃ Q : StripLp (E := Fibre) 4 →L[ℝ]
                StripW1p 0 (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4,
                (stripJetOperator 0 (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4
                  (stripDirectionalSymbol M a)).comp Q = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨κP, hκP, hRep⟩ :=
    exists_trineHeight_family_uniform_isolated_indexOne_representative ε hε hπ
  obtain ⟨κR, hκR, hRegular⟩ :=
    exists_prescribedHeight_family_uniform_isolatedRegularity_of_offCenter ε hε hπ
  obtain ⟨κC, hκC, hComponent⟩ := exists_trineHeight_family_uniform_gluingComponent ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  refine ⟨min κP (min κR κC), lt_min hκP (lt_min hκR hκC),
    fun D hH hRound δ hδ hδκ hSelected input output q ↦ ?_⟩
  have hδP := hδκ.trans_le (min_le_left _ _)
  have hRest := hδκ.trans_le (min_le_right _ _)
  have hδR := hRest.trans_le (min_le_left _ _)
  have hδC := hRest.trans_le (min_le_right _ _)
  have hIsoRegular := hRegular D hH hRound δ hδ hδR
    (fun input output u hu _ ↦ hSelected input output u hu)
  obtain ⟨u, hu, T, hPoint, hEnergy, hCert, hIndex⟩ :=
    hRep D hH hRound δ hδ hδP hIsoRegular input output q
  obtain ⟨r⟩ := hSelected input output u hu
  have hReg := r.regularity_of_nativeIndex T hδ.le hIndex
  have hComp := hComponent D hH hRound δ hδ hδC input output u hu r T hIndex
  have hD := hDecay D hH hRound input output u (γ / 2) (half_pos hγ) (half_lt_self hγ)
  exact ⟨u, hu, T, hPoint, hEnergy, hCert, hIndex, hComp,
    exists_trineSpatial_height_directional_rightInverse u T ε hε hπ hH hRound
      hCert (half_pos hγ) hD hδ hReg⟩

end JainFirst.Pairwise.TrineAmbient
