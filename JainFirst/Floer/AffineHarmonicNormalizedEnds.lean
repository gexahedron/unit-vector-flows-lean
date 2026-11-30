module

public import JainFirst.Floer.AffineHarmonicNormalization
public import JainFirst.Floer.AffineHarmonicChartLimits
import all JainFirst.Floer.AffineHarmonicChartLimits
import all JainFirst.Floer.AffineHarmonicMarkedReadback
import all JainFirst.NativeInterface.V2.StableNormalization

/-! Inherited harmonic jets with the original marked parents and arbitrary rescalings. -/

open Complex Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace MarkedAffineSplice

/-- Recover the actual original charts from a normalized affine construction
and an arbitrary rescaling of those original marked parent discs. -/
theorem harmonicEndCharts_jets_tendsto_of_normalized_readback {n m l : ℕ}
    (ds : ℕ → Domain n) (d : Domain m) (es : ℕ → Domain l) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (ψ φ : ℕ → DiscAutomorphism) (g : ℕ → BoundaryAffine)
    (π : Fin (n + 1) → Fin (m + 1)) (hπ : Surjective π) (h0 : π 0 = 0)
    (hψ : ∀ j, Tendsto (fun k ↦ (ψ k).invFun ((stableNormalizedDomain hn (ds k)).val.puncture j))
      atTop (𝓝 (d.puncture (π j))))
    (hφ : ∀ j, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture j)) atTop (𝓝 (d.puncture (π j))))
    (hOut : ∀ k, (ψ k).toFun ((es k).puncture 0) = (stableNormalizedDomain hn (ds k)).val.puncture 0)
    (hAffine : ∀ k (w : ℂ), 0 ≤ w.im →
      (outputFrame (stableNormalizedDomain hn (ds k)).val).toFun
        ((ψ k).toFun ((outputFrame (es k)).invFun ((w - I) / (w + I)))) =
        let z := ((g k).scale : ℂ) * w + ((g k).offset : ℂ)
        (z - I) / (z + I))
    (i : Fin (n + 1)) (hi : ∀ j, π j = π i → j = i) (hi0 : i = 0 ↔ π i = 0)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ endHalfStrip (decide (i = 0))) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r
        (fun p ↦ (φ k).invFun (((harmonicAffineEndRadii (ds k) hn).chart i).toFun p))
        (endHalfStrip (decide (i = 0))))
      (iteratedFDerivWithin ℝ r ((harmonicAffineEndRadii d hm).chart (π i)).toFun
        (endHalfStrip (decide (i = 0)))) atTop K := by
  let nds (k : ℕ) := (stableNormalizedDomain hn (ds k)).val
  let N (k : ℕ) := stableNormalizer hn (ds k)
  let η (k : ℕ) := (φ k).trans (N k)
  have hη (j : Fin (n + 1)) : Tendsto (fun k ↦ (η k).invFun ((nds k).puncture j)) atTop
      (𝓝 (d.puncture (π j))) := by
    refine (hφ j).congr fun k ↦ ?_
    change (φ k).invFun ((ds k).puncture j) = (φ k).invFun ((N k).invFun ((nds k).puncture j))
    rw [← stableNormalizer_puncture hn (ds k) j,
      (N k).inverse.1 (sphere_subset_closedBall ((ds k).puncture_mem_discBoundary j))]
  have ht := harmonicEndCharts_jets_tendsto_of_affine_readback nds d es hn hm ψ η g π hπ h0
    hψ hη hOut hAffine i hi hi0 K hK hKS r
  refine ht.congr (Eventually.of_forall fun k p hp ↦ ?_)
  apply iteratedFDerivWithin_congr _ (hKS hp) r
  intro w hw
  have hCD := (((harmonicAffineEndRadii (ds k) hn).chart i).mapsTo_surface hw).1
  change (φ k).invFun ((N k).invFun (((harmonicAffineEndRadii (nds k) hn).chart i).toFun w)) =
    (φ k).invFun (((harmonicAffineEndRadii (ds k) hn).chart i).toFun w)
  rw [← stableNormalizer_harmonicChart (ds k) hn i hw.2, (N k).inverse.1 hCD]

end MarkedAffineSplice

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

/-- The same result in the actual positive normalized moving-body chart, using its measured scale. -/
theorem harmonicEndCharts_jets_tendsto_of_normalizedBody {m : ℕ}
    (ds : ℕ → Domain T.sewnArity) (d : Domain m) (hm : 2 ≤ m)
    (p : ℕ → SewingParameters T.edges T.bodyCount) (hp : ∀ k, SewingPositive (p k))
    (v : Fin (T.edges + 1)) (φ : ℕ → DiscAutomorphism)
    (hDom : ∀ k, (T.affineNormalizedBodyParent hT (p k)).val =
      (stableNormalizedDomain (T.sewnArity_stable hT) (ds k)).val)
    (π : Fin (T.sewnArity + 1) → Fin (m + 1)) (hπ : Surjective π) (h0 : π 0 = 0)
    (hψ : ∀ j, Tendsto (fun k ↦ (T.affineNormalizedBodyGauge hT v (p k) (hp k)).invFun
      ((T.affineNormalizedBodyParent hT (p k)).val.puncture j)) atTop (𝓝 (d.puncture (π j))))
    (hφ : ∀ j, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture j)) atTop (𝓝 (d.puncture (π j))))
    (i : Fin (T.sewnArity + 1)) (hi : ∀ j, π j = π i → j = i) (hi0 : i = 0 ↔ π i = 0)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ endHalfStrip (decide (i = 0))) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r
        (fun z ↦ (φ k).invFun (((harmonicAffineEndRadii (ds k) (T.sewnArity_stable hT)).chart i).toFun z))
        (endHalfStrip (decide (i = 0))))
      (iteratedFDerivWithin ℝ r ((harmonicAffineEndRadii d hm).chart (π i)).toFun
        (endHalfStrip (decide (i = 0)))) atTop K := by
  apply harmonicEndCharts_jets_tendsto_of_normalized_readback ds d (fun k ↦ T.bodyDomains hT (p k).2 v)
    (T.sewnArity_stable hT) hm (fun k ↦ T.affineNormalizedBodyGauge hT v (p k) (hp k)) φ
    (fun k ↦ T.affineNormalizedBodyOutputMap hT v (p k) (hp k)) π hπ h0 ?_ hφ ?_ ?_ i hi hi0 K hK hKS r
  · intro j
    simpa only [hDom] using hψ j
  · intro k
    rw [← hDom k]
    exact T.affineNormalizedBodyGauge_output hT v (p k) (hp k)
  · intro k w hw
    rw [← hDom k]
    exact T.affineNormalizedBodyGauge_framedCayley hT v (p k) (hp k) hw

end DomainTree
end JainFirst.NativeInterface.V2

