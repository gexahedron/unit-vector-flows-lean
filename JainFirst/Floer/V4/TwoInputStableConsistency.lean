module

public import JainFirst.Floer.V4.TriangleSewingConsistency
public import JainFirst.Floer.TwoInputFirstSewing
public import JainFirst.Floer.SecondInputHamiltonianLimits
public import JainFirst.NativeInterface.V2.CommonOutputSewingLimits
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.Floer.SecondInputHamiltonianModel
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon

/-! Both one-node limits use the same prepared polygon data at every triangle. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2 NativeInterface.V2.CommonOutputSewing

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The actual triangle data shared by both of the chosen one-node families. -/
def sharedTrianglePolygonData (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (d : PolygonDomain 2) :
    PolygonData d form := preparedTriangleRepresentative (twoInputTrianglePolygonData P X J hJ) d

@[simp] theorem sharedTrianglePolygonData_normalized (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) :
    sharedTrianglePolygonData P X J hJ normalizedTriangle = twoInputTrianglePolygonData P X J hJ :=
  preparedTriangleRepresentative_normalized _

/-- The positive parent collars can be assigned simultaneously on the
normalized moduli interval. -/
theorem twoInputParentCharts_disjoint (u : SewingParameters 1 0) (hu : SewingPositive u)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (hs : secondInputDilation r hr < 1 / 16) :
    oneNodeParentDomain u ≠ (secondInputParent r hr hr').val := by
  intro h
  have he := congrArg (fun d : PolygonDomain 3 ↦ d.angle 2) h
  rw [oneNodeParentDomain_pos u hu, secondInputParent_movingAngle] at he
  have hEq : a + scaleAt u * (b - a) = b - secondInputNormalizedScale r hr * (b - a) :=
    strictMono_boundaryCayleyAngle.injective he
  have hgap : 0 < b - a := sub_pos.mpr a_lt_b
  have hpos := secondInputDilation_pos r hr
  have hn : secondInputNormalizedScale r hr < 1 / 4 := by
    unfold secondInputNormalizedScale
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hf := mul_lt_mul_of_pos_right (scaleAt_lt u) hgap
  have hright := mul_lt_mul_of_pos_right hn hgap
  linarith

/-- Along the first-input chart, every actual stable component limit satisfies the
three V4 consistency conclusions with the shared triangle assignment. -/
theorem firstInputStableConsistency_of_shared_data {m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (seq : ℕ → SewingParameters 1 0) (hu : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0)))
    (hParent : ∀ᶠ k in atTop,
      D.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain (seq k)) =
        twoInputFirstParentPolygonData P (oneNodeParentLabels X Y) J hJ (seq k) (hu k))
    (hComponents : ∀ (W : Fin 3 → O) (e : PolygonDomain 2),
      D.polygonData 2 W e = sharedTrianglePolygonData P W J hJ e)
    (Z : Fin (m + 2) → O) (d : PolygonDomain (m + 1)) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2))
    (hφ : ComponentLimit (oneNodeParentLabels X Y) Z
      (fun k ↦ oneNodeParentDomain (seq k)) d φ π) :
    StableComponentConvergence D (oneNodeParentLabels X Y) Z (fun k ↦ oneNodeParentDomain (seq k)) d φ π := by
  have hArity := oneNodeComponentLimit_arity_eq_triangle hm X Y Z seq hu hzero d φ π hφ
  subst m
  obtain ⟨i, rfl, rfl⟩ := oneNodeTriangleComponentLimit_recovers X Y Z hleft hright seq hu hzero d φ π hφ
  let ψ (k : ℕ) := oneNodeSewingGauge i (seq k)
  have hψ := oneNodeSewingGauge_componentLimit X Y hleft hright seq hu hzero i
  refine stableTriangleConsistency_of_canonical_agreement D (oneNodeParentLabels X Y) (![X, Y] i)
    (fun k ↦ oneNodeParentDomain (seq k)) d ψ φ (oneNodeCluster i) hψ hφ
    (twoInputTrianglePolygonData P (![X, Y] i) J hJ) (hComponents _ d) ?_ ?_ J
    (twoInputTrianglePolygonData_complexStructure P _ J hJ) ?_
  · intro F hF hFS
    filter_upwards [hParent, twoInputFirstParentPolygonData_compact_form P X Y hleft hright
      J hJ i seq hu hzero hF hFS] with k hk ht z hz x v
    rw [componentHamiltonian, ← PolygonData.hamiltonianForm_apply, hk]
    exact ht z hz x v
  · intro j hj _
    have hv := (oneNodeCluster_singleton_iff i j).1 hj
    have he : oneNodeCluster i j = oneNodeEndMark j := hv ▸ oneNodeCluster_endMark j
    filter_upwards [hParent] with k hk p _
    rw [hk, twoInputFirstParentPolygonData_endChart, twoInputFirstParentEndChart_apply,
      twoInputTrianglePolygonData_endChart, he, comp_apply]
    rw [← hv]
  · filter_upwards [hParent] with k hk
    intro z
    rw [hk, twoInputFirstParentPolygonData_complexStructure]

private theorem secondInputCluster_singleton_iff (i : Fin 2) (j : Fin 4) :
    (∀ k, secondInputCluster i k = secondInputCluster i j → k = j) ↔ i = secondInputEndVertex j :=
  (by decide : ∀ i j, (∀ k, secondInputCluster i k = secondInputCluster i j → k = j) ↔
    i = secondInputEndVertex j) i j

private theorem secondInputCluster_endMark (j : Fin 4) :
    secondInputCluster (secondInputEndVertex j) j = secondInputEndMark j := by
  fin_cases j <;> rfl

/-- Along the common-source second-input chart, every actual stable component
limit satisfies the same three V4 clauses and uses the same triangle data. -/
theorem secondInputStableConsistency_of_shared_data {m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr' : ∀ k, r k < 1 / 2)
    (hs : ∀ k, secondInputDilation (r k) (hr k) < 1 / 16) (hzero : Tendsto r atTop (𝓝 0))
    (hParent : ∀ᶠ k in atTop,
      D.polygonData 3 (oneNodeSecondParentLabels X Y) (secondInputParent (r k) (hr k) (hr' k)).val =
        secondInputParentPolygonData P (oneNodeSecondParentLabels X Y) J hJ (r k) (hr k) (hr' k) (hs k))
    (hComponents : ∀ (W : Fin 3 → O) (e : PolygonDomain 2),
      D.polygonData 2 W e = sharedTrianglePolygonData P W J hJ e)
    (Z : Fin (m + 2) → O) (d : PolygonDomain (m + 1)) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2))
    (hφ : ComponentLimit (oneNodeSecondParentLabels X Y) Z
      (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) d φ π) :
    StableComponentConvergence D (oneNodeSecondParentLabels X Y) Z
      (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) d φ π := by
  have hArity := secondInputComponentLimit_arity_eq_triangle hm X Y Z r hr hr' hzero d φ π hφ
  subst m
  obtain ⟨i, rfl, rfl⟩ := secondInputTriangleComponentLimit_recovers
    X Y Z hleft hright r hr hr' hzero d φ π hφ
  let ψ (k : ℕ) := secondInputComponentGauge (r k) (hr k) (hr' k) i
  have hψ := secondInputGauge_componentLimit X Y hleft hright r hr hr' hzero i
  simp only [endGauge_eq_componentGauge] at hψ
  refine stableTriangleConsistency_of_canonical_agreement D (oneNodeSecondParentLabels X Y) (![X, Y] i)
    (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) d ψ φ (secondInputCluster i) hψ hφ
    (twoInputTrianglePolygonData P (![X, Y] i) J hJ) (hComponents _ d) ?_ ?_ J
    (twoInputTrianglePolygonData_complexStructure P _ J hJ) ?_
  · intro F hF hFS
    filter_upwards [hParent, secondInputParentPolygonData_compact_form P X Y hleft hright
      J hJ i r hr hr' hs hzero hF hFS] with k hk ht z hz x v
    have hLabels : secondInputParentLabels X Y = oneNodeSecondParentLabels X Y := rfl
    rw [componentHamiltonian, ← PolygonData.hamiltonianForm_apply, hk, ← hLabels]
    exact ht z hz x v
  · intro j hj _
    have hv := (secondInputCluster_singleton_iff i j).1 hj
    have he : secondInputCluster i j = secondInputEndMark j := hv ▸ secondInputCluster_endMark j
    filter_upwards [hParent] with k hk p _
    rw [hk, secondInputParentPolygonData_endChart, secondInputParentEndChart_apply,
      twoInputTrianglePolygonData_endChart, he, comp_apply]
    rw [← hv]
  · filter_upwards [hParent] with k hk
    intro z
    rw [hk, secondInputParentPolygonData_complexStructure]

end JainFirst.Floer.V4
