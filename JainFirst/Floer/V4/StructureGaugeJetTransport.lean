module

public import JainFirst.Floer.V4.StructureGaugeTransport
public import JainFirst.Floer.SpatialJetComposition
import all JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Disc
import Mathlib.Order.Filter.Finite

/-! Arbitrary stable gauge transport of convergent structure jets. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

private def liftedGauge (f : DiscAutomorphism) (p : ℂ × E) : ℂ × E := (f.toFun p.1, p.2)

private theorem liftedGauge_contDiffWithinAt (f : DiscAutomorphism) {S : Set (ℂ × E)}
    (hS : S ⊆ Prod.fst ⁻¹' closedDisc) {p : ℂ × E} (hp : p ∈ S) :
    ContDiffWithinAt ℝ ∞ (liftedGauge f) S p := by
  obtain ⟨F, hF, hSmooth⟩ := DiscAutomorphism.exists_smooth_closedDisc_extension f
  have h : ContDiffAt ℝ ∞ (fun q : ℂ × E ↦ (F q.1, q.2)) p :=
    ((hSmooth p.1 (hS hp)).comp p contDiffAt_fst).prodMk contDiffAt_snd
  exact h.contDiffWithinAt.congr (fun q hq ↦ congrArg (fun z ↦ (z, q.2)) (hF (hS hq)).symm)
    (congrArg (fun z ↦ (z, p.2)) (hF (hS hp)).symm)

private theorem componentStructure_contDiffWithinAt_of_map {n m : ℕ}
    (D : FloerGeometry (form := form) L) (X : Fin (n + 2) → O) (e : PolygonDomain (n + 1))
    (d : PolygonDomain (m + 1)) (f : DiscAutomorphism) (x₀ : M) {p : ℂ × E}
    (hp : p ∈ d.surface ×ˢ (extChartAt I x₀).target) (hp' : f.toFun p.1 ∈ e.surface) :
    ContDiffWithinAt ℝ ∞ (componentStructure D X e f x₀)
      (d.surface ×ˢ (extChartAt I x₀).target) p := by
  let T := (extChartAt I x₀).target
  let S := d.surface ×ˢ T
  have hF := liftedGauge_contDiffWithinAt f (S := S) (fun _ hq ↦ hq.1.1) hp
  have hE : ∀ᶠ q in 𝓝[S] p, liftedGauge f q ∈ e.surface ×ˢ T := by
    have hAvoid : (range e.puncture)ᶜ ∈ 𝓝 (f.toFun p.1) :=
      (finite_range e.puncture).isClosed.isOpen_compl.mem_nhds hp'.2
    have hc : ContinuousWithinAt (fun q : ℂ × E ↦ f.toFun q.1) S p :=
      hF.continuousWithinAt.fst
    filter_upwards [self_mem_nhdsWithin, hc.eventually hAvoid] with q hq hn
    exact ⟨⟨f.mapsTo_closed hq.1.1, hn⟩, hq.2⟩
  exact ((polygonStructure_contDiffOn_inTangentCoordinates (D.polygonData (n + 1) X e) x₀)
    (liftedGauge f p) ⟨hp', hp.2⟩).comp_of_preimage_mem_nhdsWithin p hF hE

/-- Compact-uniform convergence of the actual canonical structure jets transfers to every other
rescaling of the same stable component. The intermediate functions vary with the sequence. -/
theorem componentStructure_tendsto_of_canonical_jets {n m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (ψ φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hψ : ComponentLimit X Y ds d ψ π) (hφ : ComponentLimit X Y ds d φ π) (x₀ : M)
    (hcanon : ∀ K : Set (ℂ × E), IsCompact K → K ⊆ d.surface ×ˢ (extChartAt I x₀).target →
      ∀ r : ℕ, TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
        (componentStructure D X (ds k) (ψ k) x₀) (d.surface ×ˢ (extChartAt I x₀).target))
        (iteratedFDerivWithin ℝ r (componentStructure D Y d DiscAutomorphism.refl x₀)
          (d.surface ×ˢ (extChartAt I x₀).target)) atTop K)
    (K : Set (ℂ × E)) (hK : IsCompact K) (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (componentStructure D X (ds k) (φ k) x₀) (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r (componentStructure D Y d DiscAutomorphism.refl x₀)
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  by_cases hKne : K.Nonempty
  · let T := (extChartAt I x₀).target
    let S := d.surface ×ˢ T
    let Z := Prod.fst '' K
    have hZS : Z ⊆ d.surface := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hKS hp).1
    obtain ⟨U, F, ε, hU, hZU, hF, hFs, hε, hε', hmap⟩ :=
      compact_angularGauge_region d Z (hK.image continuous_fst) (hKne.image _) hZS
    obtain ⟨a, ha, _, hformula⟩ := angularGauge_params_of_componentLimits hm X Y ds d ψ φ π hψ hφ
    let ρ (k : ℕ) := (φ k).trans (ψ k).symm
    let B := closedBall (0 : ℝ × ℂ) ε
    let L' := F ×ˢ (Prod.snd '' K)
    have hL'S : L' ⊆ S := by
      rintro ⟨z, v⟩ ⟨hz, p, hp, rfl⟩
      exact ⟨hFs hz, (hKS hp).2⟩
    have hL' : IsCompact L' := hF.prod (hK.image continuous_snd)
    have hdiff : UniqueDiffOn ℝ S := d.uniqueDiffOn_surface.prod (uniqueDiffOn_extChartAt_target x₀)
    have hSClosed : S ⊆ Prod.fst ⁻¹' closedDisc := fun _ hq ↦ hq.1.1
    have hB : ∀ᶠ k in atTop, a k ∈ B :=
      (ha.eventually (ball_mem_nhds 0 hε)).mono (fun _ hk ↦ ball_subset_closedBall hk)
    have hzero : (0 : ℝ × ℂ) ∈ B := mem_closedBall_self hε.le
    have hFK : Z ⊆ F := fun z hz ↦ by
      simpa only [angularGauge_zero] using hmap (show ((0 : ℝ × ℂ), z) ∈ B ×ˢ (closedDisc ∩ U) from
        ⟨hzero, (hZS hz).1, hZU hz⟩)
    have hIdL : MapsTo id K L' := fun p hp ↦ ⟨hFK ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    have hfL : ∀ᶠ k in atTop, MapsTo (liftedGauge (ρ k)) K L' := by
      filter_upwards [hB] with k hk p hp
      refine ⟨?_, ⟨p, hp, rfl⟩⟩
      change (ρ k).toFun p.1 ∈ F
      rw [hformula k (hKS hp).1.1]
      exact hmap ⟨hk, (hKS hp).1.1, hZU ⟨p, hp, rfl⟩⟩
    have hfS : ∀ᶠ k in atTop, ∀ p ∈ K, ∀ᶠ q in 𝓝[S] p, liftedGauge (ρ k) q ∈ S := by
      filter_upwards [hB] with k hk p hp
      have hUp : p ∈ Prod.fst ⁻¹' U := hZU ⟨p, hp, rfl⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hU.preimage continuous_fst).mem_nhds hUp)]
        with q hq hqU
      refine ⟨?_, hq.2⟩
      change (ρ k).toFun q.1 ∈ d.surface
      rw [hformula k hq.1.1]
      exact hFs (hmap ⟨hk, hq.1.1, hqU⟩)
    have hfJet (j : ℕ) : TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ j (liftedGauge (ρ k)) S)
        (iteratedFDerivWithin ℝ j id S) atTop K := by
      let read (q : (ℝ × ℂ) × (ℂ × E)) := (q.1, q.2.1)
      let G (q : (ℝ × ℂ) × (ℂ × E)) := (angularGauge (read q), q.2.2)
      have hRead : ContDiff ℝ ∞ read := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
      have hmapRead : MapsTo read (B ×ˢ S) (B ×ˢ closedDisc) := fun _ hq ↦ ⟨hq.1, hq.2.1.1⟩
      have hA : ContDiffOn ℝ ∞ angularGauge (B ×ˢ closedDisc) := fun _ hq ↦
        (angularGauge_smooth (angularGauge_param_lt_one hε' hq.1) hq.2).contDiffWithinAt
      have hG : ContDiffOn ℝ ∞ G (B ×ˢ S) :=
        (hA.comp hRead.contDiffOn hmapRead).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn
      have hJ := spatialJets_tendstoUniformlyOn_of_joint (s := a) (a := 0) (G := G) isOpen_ball
        (mem_ball_self hε) ha hdiff hK hKS (hG.mono (prod_mono ball_subset_closedBall Subset.rfl)) j
      have heq (k : ℕ) : EqOn (fun q ↦ G (a k, q)) (liftedGauge (ρ k)) S := fun q hq ↦
        congrArg (fun z ↦ (z,q.2)) (hformula k hq.1.1).symm
      have hzeroEq : EqOn (fun q ↦ G (0,q)) id S := fun q _ ↦
        congrArg (fun z ↦ (z,q.2)) (angularGauge_zero q.1)
      refine (hJ.congr (.of_forall fun k p hp ↦ ?_)).congr_right (fun p hp ↦ ?_)
      · exact iteratedFDerivWithin_congr (heq k) (hKS hp) j
      · exact iteratedFDerivWithin_congr hzeroEq (hKS hp) j
    have hmarks : ∀ᶠ k in atTop, ∀ j : Fin (n + 2), (ψ k).invFun ((ds k).puncture j) ∉ F := by
      apply Filter.eventually_all.2
      intro j
      exact (hψ.2.2.1 j).eventually (hF.isClosed.isOpen_compl.mem_nhds (fun hj ↦
        (hFs hj).2 ⟨π j, rfl⟩))
    have hgSmooth : ∀ᶠ k in atTop, ∀ p ∈ L',
        ContDiffWithinAt ℝ ∞ (componentStructure D X (ds k) (ψ k) x₀) S p := by
      filter_upwards [hmarks] with k hk p hp
      apply componentStructure_contDiffWithinAt_of_map D X (ds k) d (ψ k) x₀ (hL'S hp)
      have hpc := (hL'S hp).1.1
      refine ⟨(ψ k).mapsTo_closed hpc, ?_⟩
      rintro ⟨j, hj⟩
      apply hk j
      rw [hj, (ψ k).inverse.1 hpc]
      exact hp.1
    have h := tendstoUniformlyOn_iteratedFDerivWithin_comp (f := fun k ↦ liftedGauge (ρ k))
      (f₀ := id) (g := fun k ↦ componentStructure D X (ds k) (ψ k) x₀)
      (g₀ := componentStructure D Y d DiscAutomorphism.refl x₀) hdiff hdiff hK hKS hL'S
      contDiff_id.contDiffOn (polygonStructure_contDiffOn_inTangentCoordinates (D.polygonData (m + 1) Y d) x₀)
      hIdL (fun _ _ ↦ self_mem_nhdsWithin) hfL hfS
      (.of_forall fun k p hp ↦ liftedGauge_contDiffWithinAt (ρ k) hSClosed (hKS hp))
      hgSmooth hfJet (hcanon L' hL' hL'S) r
    refine h.congr (.of_forall fun k p hp ↦ ?_)
    apply iteratedFDerivWithin_congr _ (hKS hp) r
    intro q hq
    have hφψ : (ψ k).toFun ((ρ k).toFun q.1) = (φ k).toFun q.1 :=
      (ψ k).inverse.2 ((φ k).mapsTo_closed hq.1.1)
    change componentStructure D X (ds k) (ψ k) x₀ ((ρ k).toFun q.1,q.2) = _
    simp only [componentStructure, hφψ]
  · rw [not_nonempty_iff_eq_empty.mp hKne]
    exact tendstoUniformlyOn_empty

end JainFirst.Floer.V4

