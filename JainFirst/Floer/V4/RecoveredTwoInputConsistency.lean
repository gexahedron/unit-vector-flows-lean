module

public import JainFirst.Floer.V4.TwoInputStableConsistency
public import JainFirst.Floer.V4.StableComponentTail
public import JainFirst.NativeInterface.V2.CommonOutputSewingCoordinates
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.Floer.V4.Coherence

/-! Apply the stable consistency clauses to the original recovered parents. -/

public noncomputable section

open Filter TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2
open NativeInterface.V2.CommonOutputSewing

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

private theorem positiveParameterTail (seq : ℕ → SewingParameters 1 0)
    (hp : ∀ᶠ k in atTop, SewingPositive (seq k)) :
    ∃ posSeq : ℕ → SewingParameters 1 0, (∀ k, SewingPositive (posSeq k)) ∧ seq =ᶠ[atTop] posSeq := by
  classical
  let posSeq (k : ℕ) := if SewingPositive (seq k) then seq k else oneNodeParameter 1
  refine ⟨posSeq, ?_, hp.mono fun k hk ↦ (ite_eq_left hk).symm⟩
  intro k
  unfold posSeq
  split
  · assumption
  · exact fun _ ↦ one_pos

/-- For every normalized parent sequence tending to the actual first-input
tree, the chosen data give the stable V4 clauses on the original parents. -/
theorem firstInputStableConsistency_of_recovered_data {m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (ds : ℕ → PolygonDomain 3) (hds : ∀ k, ds k ∈ NormalizedDomain 3)
    (hTree : ∃ g, TreeConformalLimit (oneNodeParentLabels X Y) ds (oneNodeTree X Y) g)
    (hParent : ∀ (u : SewingParameters 1 0) (hu : SewingPositive u),
      D.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u) =
        twoInputFirstParentPolygonData P (oneNodeParentLabels X Y) J hJ u hu)
    (hComponents : ∀ (W : Fin 3 → O) (e : PolygonDomain 2),
      D.polygonData 2 W e = sharedTrianglePolygonData P W J hJ e)
    (Z : Fin (m + 2) → O) (d : PolygonDomain (m + 1)) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2))
    (hφ : ComponentLimit (oneNodeParentLabels X Y) Z ds d φ π) :
    StableComponentConvergence D (oneNodeParentLabels X Y) Z ds d φ π := by
  obtain ⟨seq, hseq, hzero⟩ := oneNodeSewing_recoversTree X Y ds hds hTree
  obtain ⟨posSeq, hpos, hseqeq⟩ := positiveParameterTail seq (hseq.mono fun _ h ↦ h.1)
  have htail : (fun k ↦ oneNodeParentDomain (posSeq k)) =ᶠ[atTop] ds := by
    filter_upwards [hseq, hseqeq] with k hk he
    rw [← he]
    exact hk.2
  have hmodel := firstInputStableConsistency_of_shared_data hm D P X Y hleft hright J hJ
    posSeq hpos (hzero.congr' hseqeq) (Eventually.of_forall fun k ↦ hParent _ (hpos k))
    hComponents Z d φ π (componentLimit_changeParentsEventually htail.symm hφ)
  exact hmodel.congr_parent_domains htail

/-- For every normalized parent sequence tending to the actual second-input
tree, the same chosen triangles give the stable V4 clauses on the original parents. -/
theorem secondInputStableConsistency_of_recovered_data {m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (ds : ℕ → PolygonDomain 3) (hds : ∀ k, ds k ∈ NormalizedDomain 3)
    (hTree : ∃ g, TreeConformalLimit (oneNodeSecondParentLabels X Y) ds (twoTriangleTree 1 X Y) g)
    (hParent : ∀ (u : SewingParameters 1 0) (hu : SewingPositive u),
      D.polygonData 3 (oneNodeSecondParentLabels X Y) (secondInputParent (secondInputSewingRadius u)
        (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u)).val =
        secondInputParentPolygonData P (oneNodeSecondParentLabels X Y) J hJ (secondInputSewingRadius u)
          (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u) (secondInputSewingRadius_dilation u hu))
    (hComponents : ∀ (W : Fin 3 → O) (e : PolygonDomain 2),
      D.polygonData 2 W e = sharedTrianglePolygonData P W J hJ e)
    (Z : Fin (m + 2) → O) (d : PolygonDomain (m + 1)) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2))
    (hφ : ComponentLimit (oneNodeSecondParentLabels X Y) Z ds d φ π) :
    StableComponentConvergence D (oneNodeSecondParentLabels X Y) Z ds d φ π := by
  obtain ⟨seq, hseq, hzero⟩ := secondInputSewing_recoversTree X Y ds hds hTree
  obtain ⟨posSeq, hpos, hseqeq⟩ := positiveParameterTail seq (hseq.mono fun _ h ↦ h.1)
  let r (k : ℕ) := secondInputSewingRadius (posSeq k)
  have hr (k : ℕ) : 0 < r k := secondInputSewingRadius_pos _ (hpos k)
  have hr' (k : ℕ) : r k < 1 / 2 := secondInputSewingRadius_lt _
  have hs (k : ℕ) : secondInputDilation (r k) (hr k) < 1 / 16 := secondInputSewingRadius_dilation _ (hpos k)
  have hrzero : Tendsto r atTop (𝓝 0) := secondInputSewingRadius_tendsto_zero posSeq (hzero.congr' hseqeq)
  have htail : (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) =ᶠ[atTop] ds := by
    filter_upwards [hseq, hseqeq] with k hk he
    calc
      _ = (secondInputSewingChart (posSeq k)).val := (secondInputSewingChart_apply_of_positive _ (hpos k)).symm
      _ = ds k := by
        rw [← he]
        exact hk.2
  have hmodel := secondInputStableConsistency_of_shared_data hm D P X Y hleft hright J hJ
    r hr hr' hs hrzero (Eventually.of_forall fun k ↦ hParent _ (hpos k))
    hComponents Z d φ π (componentLimit_changeParentsEventually htail.symm hφ)
  exact hmodel.congr_parent_domains htail

end JainFirst.Floer.V4
