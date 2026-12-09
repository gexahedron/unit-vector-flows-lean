module

public import JainFirst.Floer.V4.InheritedEndGaugeTransport
public import JainFirst.Floer.V4.HamiltonianGaugeTransport
public import JainFirst.NativeInterface.V2.TriangleRepresentativeTransport
import JainFirst.Floer.StableMarkedRigidity
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon

/-! Transfer the canonical normalized triangle data to the actual component limit. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The inherited ends and the two convergence assertions used in the
stable-component branch of `SeidelConsistency`. -/
abbrev StableComponentConvergence {n m : ℕ} (D : FloerGeometry (form := form) L)
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2)) : Prop :=
  InheritedEndConsistency D X Y ds d φ π ∧
  ∀ (x₀ : M) (K : Set (ℂ × E)), IsCompact K →
    K ⊆ d.surface ×ˢ (extChartAt I x₀).target → ∀ r : ℕ,
    (∀ v ∈ ({1, Complex.I} : Set ℂ),
      TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
        (fun p : ℂ × E ↦ componentHamiltonian D X (ds k) (φ k) v p.1
          ((extChartAt I x₀).symm p.2))
        (d.surface ×ˢ (extChartAt I x₀).target))
        (iteratedFDerivWithin ℝ r
          (fun p : ℂ × E ↦ componentHamiltonian D Y d DiscAutomorphism.refl v p.1
            ((extChartAt I x₀).symm p.2))
          (d.surface ×ˢ (extChartAt I x₀).target)) atTop K) ∧
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (componentStructure D X (ds k) (φ k) x₀) (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r (componentStructure D Y d DiscAutomorphism.refl x₀)
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K

/-- Use the literal datum on the normalized representative and its marked
pullback on every other representative. -/
def preparedTriangleRepresentative (T : PolygonData normalizedTriangle form) (d : PolygonDomain 2) :
    PolygonData d form := by
  classical
  exact if hd : d = normalizedTriangle then hd.symm ▸ T
    else T.pullback (triangleNormalizer d) (triangleNormalizer_puncture d)

@[simp] theorem preparedTriangleRepresentative_normalized (T : PolygonData normalizedTriangle form) :
    preparedTriangleRepresentative T normalizedTriangle = T := by
  classical
  rw [preparedTriangleRepresentative, dite_eq_left rfl]

private theorem normalizedTriangleNormalizer_apply :
    EqOn (triangleNormalizer normalizedTriangle).toFun id closedDisc :=
  (triangleNormalizer normalizedTriangle).eqOn_id_of_fixed_triangle normalizedTriangle
    (triangleNormalizer_puncture normalizedTriangle)

private theorem preparedTriangleRepresentative_form (T : PolygonData normalizedTriangle form)
    (d : PolygonDomain 2) {z : ℂ} (hz : z ∈ closedDisc) (x : M) (v : ℂ) :
    (preparedTriangleRepresentative T d).hamiltonianForm z x v =
      T.hamiltonianForm ((triangleNormalizer d).toFun z) x
        (fderivWithin ℝ (triangleNormalizer d).toFun closedDisc z v) := by
  classical
  by_cases hd : d = normalizedTriangle
  · subst d
    rw [preparedTriangleRepresentative_normalized, normalizedTriangleNormalizer_apply hz,
      fderivWithin_congr' normalizedTriangleNormalizer_apply hz,
      fderivWithin_id (DiscAutomorphism.uniqueDiffOn_closedDisc z hz)]
    rfl
  · rw [preparedTriangleRepresentative, dite_eq_right hd, PolygonData.pullback_form_apply]

private theorem preparedTriangleRepresentative_chart (T : PolygonData normalizedTriangle form)
    (d : PolygonDomain 2) (i : Fin 3) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    (triangleNormalizer d).toFun (((preparedTriangleRepresentative T d).endChart i).toFun p) =
      (T.endChart i).toFun p := by
  classical
  have hz := ((T.endChart i).mapsTo_surface hp).1
  by_cases hd : d = normalizedTriangle
  · subst d
    rw [preparedTriangleRepresentative_normalized]
    exact normalizedTriangleNormalizer_apply hz
  · rw [preparedTriangleRepresentative, dite_eq_right hd, PolygonData.pullback_endChart_apply,
      (triangleNormalizer d).inverse.2 hz]

private theorem preparedTriangleRepresentative_structure (T : PolygonData normalizedTriangle form)
    (J : SmoothAlmostComplexStructure I M) (hJ : ∀ z, T.complexStructure z = J)
    (d : PolygonDomain 2) (z : ℂ) : (preparedTriangleRepresentative T d).complexStructure z = J := by
  classical
  by_cases hd : d = normalizedTriangle
  · subst d
    rw [preparedTriangleRepresentative_normalized, hJ]
  · rw [preparedTriangleRepresentative, dite_eq_right hd, PolygonData.pullback_complexStructure, hJ]

/-- Exact agreement in the canonical triangle coordinates gives all the
stable component convergence clauses on the actual marked representative. -/
theorem stableTriangleConsistency_of_canonical_agreement
    (D : FloerGeometry (form := form) L) (X : Fin 4 → O) (Y : Fin 3 → O)
    (ds : ℕ → PolygonDomain 3) (d : PolygonDomain 2)
    (ψ φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (hψ : ComponentLimit X Y ds normalizedTriangle ψ π) (hφ : ComponentLimit X Y ds d φ π)
    (T : PolygonData normalizedTriangle form) (hT : D.polygonData 2 Y d = preparedTriangleRepresentative T d)
    (hform : ∀ F : Set ℂ, IsCompact F → F ⊆ normalizedTriangle.surface → ∀ᶠ k in atTop,
      ∀ z ∈ F, ∀ (x : M) (v : ℂ),
        componentHamiltonian D X (ds k) (ψ k) v z x = T.hamiltonianForm z x v)
    (hchart : ∀ i, (∀ j, π j = π i → j = i) → (i = 0 ↔ π i = 0) →
      ∀ᶠ k in atTop, EqOn ((D.polygonData 3 X (ds k)).endChart i).toFun
        ((ψ k).toFun ∘ (T.endChart (π i)).toFun) (endHalfStrip (decide (i = 0))))
    (J : SmoothAlmostComplexStructure I M) (hTJ : ∀ z, T.complexStructure z = J)
    (hJ : ∀ᶠ k in atTop, ∀ z, (D.polygonData 3 X (ds k)).complexStructure z = J) :
    StableComponentConvergence D X Y ds d φ π := by
  let f := triangleNormalizer d
  let σ (k : ℕ) := f.trans (ψ k)
  have hσ : ComponentLimit X Y ds d σ π :=
    componentLimit_changeRepresentative f (triangleNormalizer_puncture d)
      (fun i _ hz ↦ triangleNormalizer_image_side d i ▸ mem_image_of_mem _ hz) hψ
  constructor
  · refine inheritedEndConsistency_of_canonical_charts (by decide : 1 ≤ 1) D X Y ds d σ φ π hσ hφ ?_
    intro i hi htype
    have hb : decide (π i = 0) = decide (i = 0) := decide_eq_decide.mpr htype.symm
    filter_upwards [hchart i hi htype] with k hk p hp
    have hpp : p ∈ endHalfStrip (decide (π i = 0)) := hb.symm ▸ hp
    rw [hk hp, hT]
    change (ψ k).toFun ((T.endChart (π i)).toFun p) =
      (ψ k).toFun (f.toFun (((preparedTriangleRepresentative T d).endChart (π i)).toFun p))
    rw [preparedTriangleRepresentative_chart T d (π i) hpp]
  · intro x₀ K hK hKS r
    constructor
    · intro v _
      refine componentHamiltonian_tendsto_of_compact_agreement (by decide : 1 ≤ 1)
        D X Y ds d σ φ π hσ hφ ?_ x₀ K hK hKS r v
      intro F hF hFS
      have hmap : MapsTo f.toFun d.surface normalizedTriangle.surface :=
        d.mapsTo_surface_of_punctures f (triangleNormalizer_puncture d)
      have hFimage : IsCompact (f.toFun '' F) :=
        hF.image_of_continuousOn (f.continuous.mono (fun _ hz ↦ (hFS hz).1))
      filter_upwards [hform _ hFimage (hmap.mono_left hFS).image_subset] with k hk z hz x w
      rw [componentHamiltonian, ← PolygonData.hamiltonianForm_apply, hT]
      change (D.polygonData 3 X (ds k)).hamiltonianForm ((ψ k).toFun (f.toFun z)) x
        (fderivWithin ℝ ((ψ k).toFun ∘ f.toFun) closedDisc z w) = _
      have hz' := (hFS hz).1
      rw [f.fderivWithin_closedDisc_comp (ψ k) hz', ContinuousLinearMap.comp_apply,
        preparedTriangleRepresentative_form T d hz']
      simpa only [componentHamiltonian, ← PolygonData.hamiltonianForm_apply] using
        hk (f.toFun z) (mem_image_of_mem _ hz) x (fderivWithin ℝ f.toFun closedDisc z w)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hJ] with k hk p _
      have heq : componentStructure D X (ds k) (φ k) x₀ =
          componentStructure D Y d DiscAutomorphism.refl x₀ := by
        funext z
        simp only [componentStructure, hk, hT, preparedTriangleRepresentative_structure T J hTJ]
      rwa [heq, dist_self]

end JainFirst.Floer.V4
