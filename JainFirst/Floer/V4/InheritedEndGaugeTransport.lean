module

public import JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Coherence

/-!
# Inherited end limits in arbitrary stable component gauges

The actual selected parent charts eventually equal the pushforward of the
fixed component charts by the canonical rescalings. Every other rescaling
with the same cluster limit recovers their within-jets with zero shift.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Exact canonical agreement of the selected external charts implies the
literal inherited-end clause for any rescaling of the same stable component. -/
theorem inheritedEndConsistency_of_canonical_charts {n m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (ψ φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hψ : ComponentLimit X Y ds d ψ π) (hφ : ComponentLimit X Y ds d φ π)
    (hchart : ∀ i, (∀ j, π j = π i → j = i) → (i = 0 ↔ π i = 0) →
      ∀ᶠ k in atTop, EqOn ((D.polygonData (n + 1) X (ds k)).endChart i).toFun
        ((ψ k).toFun ∘ ((D.polygonData (m + 1) Y d).endChart (π i)).toFun)
        (endHalfStrip (decide (i = 0)))) :
    InheritedEndConsistency D X Y ds d φ π := by
  let idx (a : Fin 3) : Fin (m + 2) := ⟨a.val, a.isLt.trans_le (by omega)⟩
  have hidx : Injective idx := fun _ _ h ↦
    Fin.ext (congrArg (fun a : Fin (m + 2) ↦ a.val) h)
  choose j hj using fun a : Fin 3 ↦ hφ.1 (idx a)
  let g (k : ℕ) := (ψ k).trans (φ k).symm
  let x (k : ℕ) (a : Fin 3) := (ψ k).invFun ((ds k).puncture (j a))
  let y (k : ℕ) (a : Fin 3) := (φ k).invFun ((ds k).puncture (j a))
  let p (a : Fin 3) := d.puncture (idx a)
  have hclosed (k : ℕ) (a : Fin 3) : (ds k).puncture (j a) ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary (j a))
  have hx (a : Fin 3) : Tendsto (fun k ↦ x k a) atTop (𝓝 (p a)) := by
    simpa only [x, p, hj a] using hψ.2.2.1 (j a)
  have hy (a : Fin 3) : Tendsto (fun k ↦ y k a) atTop (𝓝 (p a)) := by
    simpa only [y, p, hj a] using hφ.2.2.1 (j a)
  have hg (k : ℕ) (a : Fin 3) : (g k).toFun (x k a) = y k a := by
    change (φ k).invFun ((ψ k).toFun ((ψ k).invFun ((ds k).puncture (j a)))) = _
    rw [(ψ k).inverse.2 (hclosed k a)]
  intro i hi htype
  have hb : decide (π i = 0) = decide (i = 0) := decide_eq_decide.mpr htype.symm
  let A := (D.polygonData (m + 1) Y d).endChart (π i)
  refine ⟨fun _ ↦ 0, fun K hK hKS ↦ ⟨Eventually.of_forall (fun _ q hq ↦ ?_), ?_⟩⟩
  · simpa only [add_zero, Prod.eta] using hKS hq
  · intro r
    have ht := discAutomorphism_tendsto_end_jets_of_three_matches g x y p
      ((polygonDomain_puncture_injective d).comp hidx) hx hy
      (fun k a ↦ (ψ k).mapsTo_closed_inv (hclosed k a)) hg A K hK (hb.symm ▸ hKS) r
    rw [hb] at ht
    refine ht.congr ?_
    filter_upwards [hchart i hi htype] with k hk q hq
    apply iteratedFDerivWithin_congr _ (hKS hq) r
    intro z hz
    simpa only [g, DiscAutomorphism.trans, DiscAutomorphism.symm, comp_apply, add_zero, Prod.eta]
      using (congrArg (φ k).invFun (hk hz)).symm

end JainFirst.Floer.V4
