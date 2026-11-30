module

public import JainFirst.Floer.AffineHarmonicChartLimits
public import JainFirst.NativeInterface.V2.SingleComponentClusterBlocks
import all JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.Floer.V4.Coherence

/-! Every stable component witness directly recovers the selected harmonic ends. -/

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace ComponentCalibration

/-- The genuine calibration uses its defining positive affine map on the closed half-plane. -/
private theorem gauge_framedCayley {n m : ℕ} (hm : 1 ≤ m) (d : Domain (m+1)) (p : Domain (n+1))
    (a b : Fin (n+1)) (hab : a < b) {w : ℂ} (hw : 0 ≤ w.im) :
    (outputFrame p).toFun ((gauge hm d p a b hab).toFun ((outputFrame d).invFun ((w-I)/(w+I)))) =
      let f := affine hm d p a b hab
      let z := (f.scale : ℂ) * w + (f.offset : ℂ)
      (z-I)/(z+I) := by
  let f := affine hm d p a b hab
  let u := (w-I)/(w+I)
  have hu : u ∈ closedDisc := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).1
  change (outputFrame p).toFun ((outputFrame p).invFun (f.gauge.toFun
    ((outputFrame d).toFun ((outputFrame d).invFun u)))) = _
  rw [(outputFrame d).inverse.2 hu, (outputFrame p).inverse.2 (f.gauge.mapsTo_closed hu)]
  exact f.gauge_cayley hw

end ComponentCalibration

namespace MarkedAffineSplice

/-- For an arbitrary stable component limit, every full inherited harmonic strip chart
converges in every derivative, using the original rescalings and marked domains. -/
theorem harmonicEndCharts_jets_tendsto_of_componentLimit {O : Type} {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)} {d : Domain (m+1)}
    {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)} (hφ : V4.ComponentLimit X Y ds d φ π)
    (i : Fin (n+2)) (hi : ∀ j, π j = π i → j = i) (hi0 : i = 0 ↔ π i = 0)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ endHalfStrip (decide (i = 0))) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r
        (fun z ↦ (φ k).invFun (((harmonicAffineEndRadii (ds k) (by omega)).chart i).toFun z))
        (endHalfStrip (decide (i = 0))))
      (iteratedFDerivWithin ℝ r ((harmonicAffineEndRadii d (by omega)).chart (π i)).toFun
        (endHalfStrip (decide (i = 0)))) atTop K := by
  let a := firstFiniteClusterIndex hφ.1 hφ.2.1 0
  let b := firstFiniteClusterIndex hφ.1 hφ.2.1 (Fin.last m)
  have ha : π a.succ = (0 : Fin (m+1)).succ := cluster_firstFiniteClusterIndex _ _ _
  have hb : π b.succ = (Fin.last m).succ := cluster_firstFiniteClusterIndex _ _ _
  have hab : a < b := (firstFiniteClusterIndex_le hφ.1 hφ.2.1 (cluster_lastFiniteClusterIndex _ _ 0)).trans_lt
    (componentLimit_lastFiniteClusterIndex_lt_first hφ (show (0 : Fin (m+1)) < Fin.last m by change 0 < m; omega))
  let ψ (k : ℕ) := ComponentCalibration.gauge hm d (ds k) a b hab
  let f (k : ℕ) := ComponentCalibration.affine hm d (ds k) a b hab
  exact harmonicEndCharts_jets_tendsto_of_affine_readback ds d (fun _ ↦ d) (by omega) (by omega) ψ φ f π
    hφ.1 hφ.2.1 (ComponentCalibration.gauge_puncture_tendsto hm hφ hab ha hb) hφ.2.2.1
    (fun k ↦ ComponentCalibration.gauge_output hm d (ds k) a b hab)
    (fun k _ hw ↦ ComponentCalibration.gauge_framedCayley hm d (ds k) a b hab hw) i hi hi0 K hK hKS r

end MarkedAffineSplice
end JainFirst.NativeInterface.V2

namespace JainFirst.Floer.V4

open NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Selecting the actual harmonic half-strips proves the literal inherited-end
condition for every stable component witness, with zero length shift. -/
theorem inheritedEndConsistency_of_harmonic_selection (D : FloerGeometry (form := form) L)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → PolygonDomain (n+1)} {d : PolygonDomain (m+1)}
    {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)} (hφ : ComponentLimit X Y ds d φ π)
    (hParent : ∀ k i, EqOn ((D.polygonData (n+1) X (ds k)).endChart i).toFun
      ((harmonicAffineEndRadii (ds k) (by omega)).chart i).toFun (endHalfStrip (decide (i = 0))))
    (hLimit : ∀ i, EqOn ((D.polygonData (m+1) Y d).endChart i).toFun
      ((harmonicAffineEndRadii d (by omega)).chart i).toFun (endHalfStrip (decide (i = 0)))) :
    InheritedEndConsistency D X Y ds d φ π := by
  intro i hi hi0
  have he : decide (π i = 0) = decide (i = 0) := decide_eq_decide.mpr hi0.symm
  refine ⟨fun _ ↦ 0, fun K hK hKS ↦ ⟨Eventually.of_forall (fun _ p hp ↦ ?_), ?_⟩⟩
  · simpa only [add_zero, Prod.eta] using hKS hp
  · intro r
    have ht := harmonicEndCharts_jets_tendsto_of_componentLimit hn hm hφ i hi hi0 K hK hKS r
    refine (ht.congr (Eventually.of_forall fun k p hp ↦ ?_)).congr_right (fun p hp ↦ ?_)
    · apply iteratedFDerivWithin_congr _ (hKS hp) r
      intro z hz
      simpa only [add_zero,Prod.eta] using congrArg (φ k).invFun (hParent k i hz).symm
    · apply iteratedFDerivWithin_congr _ (hKS hp) r
      intro z hz
      exact (hLimit (π i) (he.symm ▸ hz)).symm

end JainFirst.Floer.V4

