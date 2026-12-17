module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationField
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain

/-!
# Compact localization of the actual spatial coordinate readout

The fixed compact feature image and a displacement ball permit a smooth
extension of the finite inverse coordinates. A compact test on the
interior localizes this smooth readout in the strip variable.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 130000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion D
local notation "feat" => roundGraphSpatialFeatures G φ u T
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "phys" => stripMap u.map

/-- The exact inverse readout times a fixed interior test has a global
smooth realization with the same support in the strip variable. -/
theorem exists_roundGraphSpatialAveragedKernel (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hSupp : tsupport β ⊆ openStrip) (ℓ : Fibre →L[ℝ] ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U) (hFeat : range feat ⊆ U)
    (Q : Features × Amb → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Amb) ρ)) :
    ∃ K : Point × Amb → ℝ, ContDiff ℝ ∞ K ∧
      (∀ z y, z ∉ tsupport β → K (z, y) = 0) ∧
      ∀ z y, ‖y - ι (phys z)‖ < ρ / 2 →
        K (z, y) = β z * ℓ (Q (χ z, y - ι (phys z))) := by
  let C := range feat ×ˢ closedBall (0 : Amb) (ρ / 2)
  have hC : IsCompact C := (isCompact_range (roundGraphSpatialFeatures G φ u T).continuous).prod
    (isCompact_closedBall (0 : Amb) (ρ / 2))
  have hCU : C ⊆ U ×ˢ ball (0 : Amb) ρ := prod_mono hFeat (closedBall_subset_ball (half_lt_self hρ))
  obtain ⟨Q', hQ', _, _, _, hEq⟩ := hQ.exists_contDiff_eventuallyEq_on_isCompact hC (hU.prod isOpen_ball) hCU
  let c : Point → Amb := ι ∘ phys
  let R (z : Point × Amb) := (χ z.1, z.2 - c z.1)
  let K (z : Point × Amb) := β z.1 • ℓ (Q' (R z))
  have hc : ContDiffOn ℝ ∞ c closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  let W := openStrip ×ˢ (univ : Set Amb)
  have hW : IsOpen W := (isOpen_Ioo.preimage continuous_snd).prod isOpen_univ
  have hMaps : MapsTo (Prod.fst : Point × Amb → Point) W closedStrip :=
    fun _ hz ↦ Ioo_subset_Icc_self hz.1
  have hR : ContDiffOn ℝ ∞ R W :=
    ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).comp contDiff_fst.contDiffOn hMaps).prodMk
      (contDiff_snd.contDiffOn.sub (hc.comp contDiff_fst.contDiffOn hMaps))
  have hConc : ContDiffOn ℝ ∞ (fun z : Point × Amb ↦ ℓ (Q' (R z))) W :=
    ℓ.contDiff.comp_contDiffOn (hQ'.comp_contDiffOn hR)
  have hBW : tsupport (β ∘ (Prod.fst : Point × Amb → Point)) ⊆ W := by
    intro p hp
    exact ⟨hSupp (tsupport_comp_subset_preimage β continuous_fst hp), mem_univ _⟩
  have hK : ContDiff ℝ ∞ K := hConc.contDiff_smul_of_tsupport_subset hW
    (hβ.comp contDiff_fst).contDiffOn hBW
  refine ⟨K, hK, fun z y hz ↦ ?_, fun z y hy ↦ ?_⟩
  · change β z • ℓ (Q' (R (z, y))) = 0
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  · have hPoint : R (z, y) ∈ C :=
      ⟨mem_range_self (stripParameter z.1, chordParameter z.2),
        mem_closedBall_zero_iff.2 hy.le⟩
    change β z * ℓ (Q' (R (z, y))) = β z * ℓ (Q (R (z, y)))
    rw [(hEq _ hPoint).self_of_nhds]

end JainFirst.Floer.V4

