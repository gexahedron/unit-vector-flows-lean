module

public import JainFirst.Unconditional.SelectedSection.ConsumerFit
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecovery
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A compactly supported observation of the original retained tube. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageQuotient

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D

local instance phaseKernelExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance phaseKernelManifold : IsManifold (sphereProductModel D) ∞ Pt :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- A smooth physical observation agrees with the exact finite-coordinate
inverse near the entire original strip. Its source support is interior. -/
theorem exists_phaseKernel {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β) (hSupp : tsupport β ⊆ Floer.openStrip)
    (ℓ : Fibre →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (U : Set Features) (hU : IsOpen U)
    (hFeat : range (mixedStageCompatibleCoreSpatialFeatures G axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) ⊆ U)
    (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ)) :
    ∃ K : Point × Ambient → ℝ, ContDiff ℝ ∞ K ∧
      (∀ z y, z ∉ tsupport β → K (z,y) = 0) ∧
      ∀ z y, ‖y - ι (stripMap u.map z)‖ < ρ / 2 →
        K (z,y) = β z * ℓ (Q
          (mixedStageCompatibleCoreSpatialFeatureMap G axes
            (MixedStageCompatibleCoreMap.ofStrip G u) C.frame z,
            y - ι (stripMap u.map z))) := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let feature := mixedStageCompatibleCoreSpatialFeatures G axes m C.frame
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes m C.frame
  let K₀ := range feature ×ˢ closedBall (0 : Ambient) (ρ / 2)
  let : ProperSpace Ambient := FiniteDimensional.proper ℝ Ambient
  let : ProperSpace (Features × Ambient) := FiniteDimensional.proper ℝ (Features × Ambient)
  have hK₀ : IsCompact K₀ :=
    (isCompact_range feature.continuous).prod (isCompact_closedBall (0 : Ambient) (ρ / 2))
  have hKU : K₀ ⊆ U ×ˢ ball (0 : Ambient) ρ :=
    prod_mono hFeat (closedBall_subset_ball (half_lt_self hρ))
  obtain ⟨Q',hQ',_,_,_,hEq⟩ :=
    hQ.exists_contDiff_eventuallyEq_on_isCompact hK₀ (hU.prod isOpen_ball) hKU
  let c : Point → Ambient := ι ∘ stripMap u.map
  let R (p : Point × Ambient) := (χ p.1,p.2 - c p.1)
  let K (p : Point × Ambient) := β p.1 • ℓ (Q' (R p))
  have hc : ContDiffOn ℝ ∞ c Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  let B := Floer.openStrip ×ˢ (univ : Set Ambient)
  have hB : IsOpen B := (isOpen_Ioo.preimage continuous_snd).prod isOpen_univ
  have hMaps : MapsTo (Prod.fst : Point × Ambient → Point) B Floer.closedStrip :=
    fun _ hz ↦ Ioo_subset_Icc_self hz.1
  have hR : ContDiffOn ℝ ∞ R B :=
    ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m C.frame).comp
      contDiff_fst.contDiffOn hMaps).prodMk
        (contDiff_snd.contDiffOn.sub (hc.comp contDiff_fst.contDiffOn hMaps))
  have hConc : ContDiffOn ℝ ∞ (fun z : Point × Ambient ↦ ℓ (Q' (R z))) B :=
    ℓ.contDiff.comp_contDiffOn (hQ'.comp_contDiffOn hR)
  have hβB : tsupport (β ∘ (Prod.fst : Point × Ambient → Point)) ⊆ B := by
    intro p hp
    exact ⟨hSupp (tsupport_comp_subset_preimage β continuous_fst hp),mem_univ _⟩
  have hK : ContDiff ℝ ∞ K := hConc.contDiff_smul_of_tsupport_subset hB
    (hβ.comp contDiff_fst).contDiffOn hβB
  refine ⟨K,hK,fun z y hz ↦ ?_,fun z y hy ↦ ?_⟩
  · change β z • ℓ (Q' (R (z,y))) = 0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  · have hPoint : R (z,y) ∈ K₀ :=
      ⟨mem_range_self (stripParameter z.1,chordParameter z.2),
        mem_closedBall_zero_iff.mpr hy.le⟩
    change β z * ℓ (Q' (R (z,y))) = β z * ℓ (Q (R (z,y)))
    rw [(hEq _ hPoint).self_of_nhds]

end JainFirst.Pairwise.NativeSelectedStageQuotient
