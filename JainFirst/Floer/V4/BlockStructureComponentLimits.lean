module

public import JainFirst.Floer.CalibratedBlockStructureSmooth
public import JainFirst.Floer.ConsecutiveBlockCalibratedMasks
public import JainFirst.Floer.V4.StructureGaugeJetTransport
public import JainFirst.NativeInterface.V2.ComponentCalibrationLabels
import JainFirst.NativeInterface.V2.SingleComponentCompactGeometry
import all JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.NativeInterface.V2.SingleComponentClusterBlocks

/-! The selected block structure has the actual V4 stable component jet limits. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

open NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {L : O → Set M}
  {n m : ℕ} {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
  {ds : ℕ → PolygonDomain (n + 1)} {d : PolygonDomain (m + 1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}

private theorem blockStructure_tendsto_calibrated
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (h₀ : form.Compatible J₀)
    (hm : 1 ≤ m) (hφ : ComponentLimit X Y ds d φ π)
    (hParent : ∀ k, EqOn ((D.polygonData (n + 1) X (ds k)).complexStructure)
      (blockStructure P X h₀ (ds k)) (ds k).surface)
    (hLimit : EqOn ((D.polygonData (m + 1) Y d).complexStructure) (blockStructure P Y h₀ d) d.surface)
    {a b : Fin (n + 1)} (hab : a < b)
    (ha : π a.succ = (0 : Fin (m + 1)).succ) (hb : π b.succ = (Fin.last m).succ)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (componentStructure D X (ds k) (ComponentCalibration.gauge hm d (ds k) a b hab) x₀)
      (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r (componentStructure D Y d DiscAutomorphism.refl x₀)
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  by_cases hKne : K.Nonempty
  · let T := (extChartAt I x₀).target
    let S := d.surface ×ˢ T
    let Z := Prod.fst '' K
    have hZS : Z ⊆ d.surface := by
      rintro _ ⟨p,hp,rfl⟩
      exact (hKS hp).1
    obtain ⟨U₀,F,ε,hU₀,hZU,hF,hFS,hε,_,hMap⟩ :=
      compact_angularGauge_region d Z (hK.image continuous_fst) (hKne.image _) hZS
    have hWF : d.surface ∩ U₀ ⊆ F := by
      intro z hz
      have h := hMap (show ((0 : ℝ × ℂ),z) ∈ closedBall 0 ε ×ˢ (closedDisc ∩ U₀) from
        ⟨mem_closedBall_self hε.le,hz.1.1,hz.2⟩)
      rwa [angularGauge_zero] at h
    let W := S ∩ Prod.fst ⁻¹' U₀
    have hKW : K ⊆ W := fun _ hp ↦ ⟨hKS hp,hZU ⟨_,hp,rfl⟩⟩
    have hD (f : ℂ × E → E →L[ℝ] E) {p : ℂ × E} (hp : p ∈ K) :
        iteratedFDerivWithin ℝ r f W p = iteratedFDerivWithin ℝ r f S p :=
      iteratedFDerivWithin_inter_open (hU₀.preimage continuous_fst) (hKW hp).2
    have hUniq : UniqueDiffOn ℝ W := (d.uniqueDiffOn_surface.prod (uniqueDiffOn_extChartAt_target x₀)).inter
      (hU₀.preimage continuous_fst)
    let g (k : ℕ) := ComponentCalibration.gauge hm d (ds k) a b hab
    let β := calibratedBlockStructureParameters hm hφ a b
    let β₀ := limitBlockStructureParameters d π
    obtain ⟨U,V,hU,_,hβ₀,hFV,hSmooth⟩ := exists_projectiveBlockStructure_smoothNearCompact
      hm hφ P h₀ F hF hFS x₀
    let J (p : ((Fin (n + 1) → ℂ) × (ConsecutiveMarkBlock (m + 1) → ℝ)) × (ℂ × E)) :=
      inTangentCoordinates I I id id
        ((projectiveBlockStructure P Y h₀ d (componentLimit_blockLayout hm hφ).expandBlock
          (p.1,p.2.1)).toEndomorphism) x₀ ((extChartAt I x₀).symm p.2.2)
    have hWSub : W ⊆ (d.surface ∩ V) ×ˢ T := fun _ hp ↦
      ⟨⟨hp.1.1,hFV (hWF ⟨hp.1.1,hp.2⟩)⟩,hp.1.2⟩
    have hunif := spatialJets_tendstoUniformlyOn_of_joint (G := J) hU hβ₀
      (calibratedBlockStructureParameters_tendsto hm hφ hab ha hb) hUniq hK hKW
        (hSmooth.mono (prod_mono Subset.rfl hWSub)) r
    have hSurface := eventually_mapsTo_parentSurface_of_pulledPunctures ds d g π
      (ComponentCalibration.gauge_puncture_tendsto hm hφ hab ha hb) hF hFS
    have hZeros := calibrated_unexpandedMask_eventually_eq_zero hm hφ hab ha hb hF hFS
    refine (hunif.congr ?_).congr_right ?_
    · filter_upwards [hSurface,hZeros] with k hk hZero p hp
      have hEq : EqOn (fun q ↦ J (β k,q)) (componentStructure D X (ds k) (g k) x₀) W := by
        intro q hq
        have hzF : q.1 ∈ F := hWF ⟨hq.1.1,hq.2⟩
        have hz := hFS hzF
        have hmapped := hk hzF
        have hJ := projectiveBlockStructure_calibrated_eq hm hφ P h₀ hab k hz hmapped (hZero q.1 hzF)
        change _ = blockStructure P X h₀ (ds k) ((g k).toFun q.1) at hJ
        simp only [J,β,componentStructure,hJ, hParent k hmapped]
      rw [iteratedFDerivWithin_congr hEq (hKW hp) r, hD _ hp]
    · intro p hp
      have hEq : EqOn (fun q ↦ J (β₀,q)) (componentStructure D Y d DiscAutomorphism.refl x₀) W := by
        intro q hq
        have hJ := projectiveBlockStructure_limit_eq hm hφ P h₀ hq.1.1
        simp only [J,β₀,componentStructure,DiscAutomorphism.refl,id_eq,hJ,hLimit hq.1.1]
      rw [iteratedFDerivWithin_congr hEq (hKW hp) r, hD _ hp]
  · rw [not_nonempty_iff_eq_empty.mp hKne]
    exact tendstoUniformlyOn_empty

/-- Selecting the actual consecutive-block structures proves literal stable V4 convergence in every
witness gauge. The calibrated proof uses the same source sides and all compact spatial jets. -/
theorem componentStructure_tendsto_of_block_selection
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (h₀ : form.Compatible J₀)
    (_hn : 1 ≤ n) (hm : 1 ≤ m) (hφ : ComponentLimit X Y ds d φ π)
    (hParent : ∀ k, EqOn ((D.polygonData (n + 1) X (ds k)).complexStructure)
      (blockStructure P X h₀ (ds k)) (ds k).surface)
    (hLimit : EqOn ((D.polygonData (m + 1) Y d).complexStructure) (blockStructure P Y h₀ d) d.surface)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (componentStructure D X (ds k) (φ k) x₀)
      (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r (componentStructure D Y d DiscAutomorphism.refl x₀)
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  let a := firstFiniteClusterIndex hφ.1 hφ.2.1 0
  let b := firstFiniteClusterIndex hφ.1 hφ.2.1 (Fin.last m)
  have ha : π a.succ = (0 : Fin (m + 1)).succ := cluster_firstFiniteClusterIndex _ _ _
  have hb : π b.succ = (Fin.last m).succ := cluster_firstFiniteClusterIndex _ _ _
  have hab : a < b := (firstFiniteClusterIndex_le hφ.1 hφ.2.1 (cluster_lastFiniteClusterIndex _ _ 0)).trans_lt
    (componentLimit_lastFiniteClusterIndex_lt_first hφ (show (0 : Fin (m + 1)) < Fin.last m by change 0 < m; omega))
  let g (k : ℕ) := ComponentCalibration.gauge hm d (ds k) a b hab
  exact componentStructure_tendsto_of_canonical_jets hm D X Y ds d g φ π
    (ComponentCalibration.gauge_componentLimit hm hφ hab ha hb) hφ x₀
    (blockStructure_tendsto_calibrated D P h₀ hm hφ hParent hLimit hab ha hb x₀) K hK hKS r

end JainFirst.Floer.V4

