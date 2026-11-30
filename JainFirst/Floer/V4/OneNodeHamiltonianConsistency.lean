module

public import JainFirst.Floer.OneNodeHamiltonianSewing
public import JainFirst.Floer.V4.HamiltonianGaugeTransport
public import JainFirst.Floer.V4.InheritedEndGaugeTransport
import JainFirst.Floer.StableMarkedRigidity
import JainFirst.NativeInterface.V2.TriangleRepresentativeTransport
import all JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon

/-!
# Hamiltonian convergence at the first-input boundary of the quadrilateral

When one geometry chooses the sewn parents along a positive sequence and the
fixed triangle at its limit, the Hamiltonian clause of V4 consistency follows
for every rescaling with the same cluster map.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Keep the prepared triangle as the literal normalized datum and pull it
back by the marked normalizer at every other representative. -/
def oneNodePreparedTriangleData (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : PolygonDomain 2) :
    PolygonData d form := by
  classical
  exact if hd : d = normalizedTriangle then hd.symm ▸ oneNodeTrianglePolygonData P X J hJ
    else (oneNodeTrianglePolygonData P X J hJ).pullback
      (triangleNormalizer d) (triangleNormalizer_puncture d)

@[simp] theorem oneNodePreparedTriangleData_normalized (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) :
    oneNodePreparedTriangleData P X J hJ normalizedTriangle = oneNodeTrianglePolygonData P X J hJ := by
  classical
  rw [oneNodePreparedTriangleData, dite_eq_left rfl]

private theorem triangleNormalizer_normalized_eqOn :
    EqOn (triangleNormalizer normalizedTriangle).toFun id closedDisc :=
  (triangleNormalizer normalizedTriangle).eqOn_id_of_fixed_triangle normalizedTriangle
    (triangleNormalizer_puncture normalizedTriangle)

private theorem oneNodePreparedTriangleData_form (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : PolygonDomain 2)
    {z : ℂ} (hz : z ∈ closedDisc) (x : M) (v : ℂ) :
    (oneNodePreparedTriangleData P X J hJ d).hamiltonianForm z x v =
      (oneNodeTrianglePolygonData P X J hJ).hamiltonianForm ((triangleNormalizer d).toFun z) x
        (fderivWithin ℝ (triangleNormalizer d).toFun closedDisc z v) := by
  classical
  by_cases hd : d = normalizedTriangle
  · subst d
    have hval := triangleNormalizer_normalized_eqOn hz
    have hD := fderivWithin_congr' (𝕜 := ℝ) triangleNormalizer_normalized_eqOn hz
    rw [oneNodePreparedTriangleData_normalized, hval, hD,
      fderivWithin_id (DiscAutomorphism.uniqueDiffOn_closedDisc z hz)]
    rfl
  · rw [oneNodePreparedTriangleData, dite_eq_right hd, PolygonData.pullback_form_apply]

private theorem oneNodePreparedTriangleData_chart (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : PolygonDomain 2)
    (i : Fin 3) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    (triangleNormalizer d).toFun (((oneNodePreparedTriangleData P X J hJ d).endChart i).toFun p) =
      (oneNodeAlignedTriangleChart i).toFun p := by
  classical
  have hclosed := ((oneNodeAlignedTriangleChart i).mapsTo_surface hp).1
  by_cases hd : d = normalizedTriangle
  · subst d
    rw [oneNodePreparedTriangleData_normalized, oneNodeTrianglePolygonData_endChart]
    exact triangleNormalizer_normalized_eqOn hclosed
  · rw [oneNodePreparedTriangleData, dite_eq_right hd, PolygonData.pullback_endChart_apply,
      oneNodeTrianglePolygonData_endChart, (triangleNormalizer d).inverse.2 hclosed]

private theorem oneNodePreparedTriangleData_structure (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : PolygonDomain 2) (z : ℂ) :
    (oneNodePreparedTriangleData P X J hJ d).complexStructure z = J := by
  classical
  by_cases hd : d = normalizedTriangle
  · subst d
    rw [oneNodePreparedTriangleData_normalized, oneNodeTrianglePolygonData_complexStructure]
  · rw [oneNodePreparedTriangleData, dite_eq_right hd, PolygonData.pullback_complexStructure,
      oneNodeTrianglePolygonData_complexStructure]

private theorem canonical_firstInput_componentLimit (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (i : Fin 2)
    (seq : ℕ → SewingParameters 1 0) (hu : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) (d : PolygonDomain 2) :
    ComponentLimit (oneNodeParentLabels X Y) (![X, Y] i)
      (fun k ↦ oneNodeParentDomain (seq k)) d
      (fun k ↦ (triangleNormalizer d).trans (oneNodeSewingGauge i (seq k))) (oneNodeCluster i) :=
  componentLimit_changeRepresentative (triangleNormalizer d) (triangleNormalizer_puncture d)
    (fun j _ hz ↦ triangleNormalizer_image_side d j ▸ mem_image_of_mem _ hz)
    (oneNodeSewingGauge_componentLimit X Y hleft hright seq hu hzero i)

/-- The same geometry's chosen one-node family satisfies the V4 Hamiltonian
limit for either triangle in its actual marked presentation and any rescaling
with its cluster map. Only eventual agreement with the chosen parents is needed. -/
theorem oneNodeComponentHamiltonian_tendsto_of_selected_data
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin 2)
    (seq : ℕ → SewingParameters 1 0) (hu : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0)))
    (hParent : ∀ᶠ k in atTop,
      D.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain (seq k)) =
        oneNodeParentPolygonData P (oneNodeParentLabels X Y) J hJ (seq k) (hu k))
    (d : PolygonDomain 2)
    (hComponent : D.polygonData 2 (![X, Y] i) d = oneNodePreparedTriangleData P (![X, Y] i) J hJ d)
    (φ : ℕ → DiscAutomorphism)
    (hφ : ComponentLimit (oneNodeParentLabels X Y) (![X, Y] i)
      (fun k ↦ oneNodeParentDomain (seq k)) d φ (oneNodeCluster i))
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (r : ℕ) (v : ℂ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (fun p : ℂ × E ↦ componentHamiltonian D (oneNodeParentLabels X Y)
        (oneNodeParentDomain (seq k)) (φ k) v p.1 ((extChartAt I x₀).symm p.2))
      (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r
        (fun p : ℂ × E ↦ componentHamiltonian D (![X, Y] i) d
          DiscAutomorphism.refl v p.1 ((extChartAt I x₀).symm p.2))
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  let f := triangleNormalizer d
  let ψ (k : ℕ) := f.trans (oneNodeSewingGauge i (seq k))
  have hψ := canonical_firstInput_componentLimit X Y hleft hright i seq hu hzero d
  refine componentHamiltonian_tendsto_of_compact_agreement (by decide : 1 ≤ 1)
    D (oneNodeParentLabels X Y) (![X, Y] i) (fun k ↦ oneNodeParentDomain (seq k))
    d ψ φ (oneNodeCluster i) hψ hφ ?_ x₀ K hK hKS r v
  intro F hF hFS
  have hmap : MapsTo f.toFun d.surface normalizedTriangle.surface :=
    d.mapsTo_surface_of_punctures f (triangleNormalizer_puncture d)
  have hFimage : IsCompact (f.toFun '' F) :=
    hF.image_of_continuousOn (f.continuous.mono (fun _ hz ↦ (hFS hz).1))
  have hFsurface : f.toFun '' F ⊆ normalizedTriangle.surface := (hmap.mono_left hFS).image_subset
  filter_upwards [hParent,
    oneNodeParentPolygonData_compact_form P X Y hleft hright J hJ i seq hu hzero hFimage hFsurface]
    with k hq hk z hz x w
  have hzclosed := (hFS hz).1
  let g := oneNodeSewingGauge i (seq k)
  rw [componentHamiltonian, ← PolygonData.hamiltonianForm_apply, hq, hComponent]
  change (oneNodeParentPolygonData P (oneNodeParentLabels X Y) J hJ (seq k) (hu k)).hamiltonianForm
    (g.toFun (f.toFun z)) x (fderivWithin ℝ (g.toFun ∘ f.toFun) closedDisc z w) = _
  rw [f.fderivWithin_closedDisc_comp g hzclosed, ContinuousLinearMap.comp_apply,
    oneNodePreparedTriangleData_form _ _ _ _ _ hzclosed]
  exact hk (f.toFun z) (mem_image_of_mem _ hz) x (fderivWithin ℝ f.toFun closedDisc z w)

/-- The actual chosen one-node data satisfy all three stable V4 clauses along
the first-input family, for either component and every rescaling with its
cluster map. The external charts are the selected aligned charts. -/
theorem oneNodeStableConsistency_of_selected_component_data
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin 2)
    (seq : ℕ → SewingParameters 1 0) (hu : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0)))
    (hParent : ∀ᶠ k in atTop,
      D.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain (seq k)) =
        oneNodeParentPolygonData P (oneNodeParentLabels X Y) J hJ (seq k) (hu k))
    (d : PolygonDomain 2)
    (hComponent : D.polygonData 2 (![X, Y] i) d = oneNodePreparedTriangleData P (![X, Y] i) J hJ d)
    (φ : ℕ → DiscAutomorphism)
    (hφ : ComponentLimit (oneNodeParentLabels X Y) (![X, Y] i)
      (fun k ↦ oneNodeParentDomain (seq k)) d φ (oneNodeCluster i)) :
    InheritedEndConsistency D (oneNodeParentLabels X Y) (![X, Y] i)
      (fun k ↦ oneNodeParentDomain (seq k)) d φ (oneNodeCluster i) ∧
    ∀ (x₀ : M) (K : Set (ℂ × E)), IsCompact K →
      K ⊆ d.surface ×ˢ (extChartAt I x₀).target → ∀ r : ℕ,
      (∀ v ∈ ({1, Complex.I} : Set ℂ),
        TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
          (fun p : ℂ × E ↦ componentHamiltonian D (oneNodeParentLabels X Y)
            (oneNodeParentDomain (seq k)) (φ k) v p.1 ((extChartAt I x₀).symm p.2))
          (d.surface ×ˢ (extChartAt I x₀).target))
          (iteratedFDerivWithin ℝ r
            (fun p : ℂ × E ↦ componentHamiltonian D (![X, Y] i) d
              DiscAutomorphism.refl v p.1 ((extChartAt I x₀).symm p.2))
            (d.surface ×ˢ (extChartAt I x₀).target)) atTop K) ∧
      TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
        (componentStructure D (oneNodeParentLabels X Y) (oneNodeParentDomain (seq k)) (φ k) x₀)
        (d.surface ×ˢ (extChartAt I x₀).target))
        (iteratedFDerivWithin ℝ r
          (componentStructure D (![X, Y] i) d DiscAutomorphism.refl x₀)
          (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  let f := triangleNormalizer d
  let ψ (k : ℕ) := f.trans (oneNodeSewingGauge i (seq k))
  have hψ := canonical_firstInput_componentLimit X Y hleft hright i seq hu hzero d
  constructor
  · refine inheritedEndConsistency_of_canonical_charts (by decide : 1 ≤ 1)
      D (oneNodeParentLabels X Y) (![X, Y] i) (fun k ↦ oneNodeParentDomain (seq k))
      d ψ φ (oneNodeCluster i) hψ hφ ?_
    intro j hj htype
    have hver : i = oneNodeEndVertex j := (oneNodeCluster_singleton_iff i j).1 hj
    have hmark : oneNodeCluster i j = oneNodeEndMark j := hver ▸ oneNodeCluster_endMark j
    have hb : decide (oneNodeEndMark j = 0) = decide (j = 0) := by
      rw [← hmark]
      exact decide_eq_decide.mpr htype.symm
    filter_upwards [hParent] with k hk p hp
    have hpc : p ∈ endHalfStrip (decide (oneNodeEndMark j = 0)) := hb.symm ▸ hp
    rw [hk, oneNodeParentPolygonData_endChart, comp_apply, hComponent, hmark,
      oneNodeParentEndChart_apply]
    simp only [ψ, f, DiscAutomorphism.trans, comp_apply, hver]
    rw [oneNodePreparedTriangleData_chart _ _ _ _ _ _ hpc]
  · intro x₀ K hK hKS r
    refine ⟨fun v _ ↦ oneNodeComponentHamiltonian_tendsto_of_selected_data
      D P X Y hleft hright J hJ i seq hu hzero hParent d hComponent φ hφ x₀ K hK hKS r v, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hParent] with k hk p _
    have heq : componentStructure D (oneNodeParentLabels X Y) (oneNodeParentDomain (seq k)) (φ k) x₀ =
        componentStructure D (![X, Y] i) d DiscAutomorphism.refl x₀ := by
      funext z
      simp only [componentStructure, hk, hComponent, oneNodeParentPolygonData_complexStructure,
        oneNodePreparedTriangleData_structure]
    rw [heq, dist_self]
    exact hε

end JainFirst.Floer.V4
