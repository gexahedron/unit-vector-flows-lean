module

public import JainFirst.Floer.V4.SpatialJetConvergence
import all JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Disc
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart

/-! All-order structure convergence under an arbitrary rescaling of the same stable component. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The actual coefficient of a polygon structure in a fixed tangent trivialization is smooth
within the literal punctured source and extended target chart. -/
theorem polygonStructure_contDiffOn_inTangentCoordinates {n : ℕ} {d : PolygonDomain n}
    (Q : PolygonData d form) (x₀ : M) :
    ContDiffOn ℝ ∞
      (fun p : ℂ × E ↦ inTangentCoordinates I I id id
        (Q.complexStructure p.1).toEndomorphism x₀ ((extChartAt I x₀).symm p.2))
      (d.surface ×ˢ (extChartAt I x₀).target) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let eh := trivializationAt (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x₀
  let read (p : ℂ × E) := (p.1, (extChartAt I x₀).symm p.2)
  let W := d.surface ×ˢ (extChartAt I x₀).target
  let V := d.surface ×ˢ e.baseSet
  have hSnd : ContMDiffOn 𝓘(ℝ, ℂ × E) 𝓘(ℝ, E) ∞ (@Prod.snd ℂ E) W :=
    contDiff_snd.contDiffOn.contMDiffOn
  have hread : ContMDiffOn 𝓘(ℝ, ℂ × E) (𝓘(ℝ, ℂ).prod I) ∞ read W :=
    contDiff_fst.contDiffOn.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp hSnd (fun _ hp ↦ hp.2))
  have hmap : MapsTo read W V := fun _ hp ↦
    ⟨hp.1, TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hp.2⟩
  have hG := (eh.contMDiffOn_iff (IM := 𝓘(ℝ, ℂ).prod I) (n := ∞)
    (f := fun p : ℂ × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
      ((Q.complexStructure p.1).toEndomorphism p.2))
    (s := V) (fun _ hp ↦ eh.mem_source.2 ⟨hp.2, hp.2⟩)).1
      (Q.smoothStructure.mono (prod_mono Subset.rfl (subset_univ _)))
  exact (hG.2.comp hread hmap).contDiffOn

omit [IsManifold I ∞ M] in
private theorem componentModel_tendsto_of_compact_agreement
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n m : ℕ} (hm : 1 ≤ m) (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (ψ φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hψ : ComponentLimit X Y ds d ψ π) (hφ : ComponentLimit X Y ds d φ π)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (r : ℕ)
    (g : ℂ × E → G) (hg : ContDiffOn ℝ ∞ g (d.surface ×ˢ (extChartAt I x₀).target))
    (f : ℕ → ℂ × E → G)
    (hcanon : ∀ F : Set ℂ, IsCompact F → F ⊆ d.surface → ∀ᶠ k in atTop,
      EqOn (fun q : ℂ × E ↦ f k ((ψ k).toFun q.1, q.2)) g
        (F ×ˢ (extChartAt I x₀).target)) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r (fun p : ℂ × E ↦ f k ((φ k).toFun p.1, p.2))
        (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r g (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  by_cases hKne : K.Nonempty
  · let Z := Prod.fst '' K
    have hZs : Z ⊆ d.surface := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hKS hp).1
    obtain ⟨U, F, ε, hU, hZU, hF, hFs, hε, hε', hmap⟩ :=
      compact_angularGauge_region d Z (hK.image continuous_fst) (hKne.image _) hZs
    obtain ⟨a, ha, _, hformula⟩ := angularGauge_params_of_componentLimits hm X Y ds d ψ φ π hψ hφ
    let P := closedBall (0 : ℝ × ℂ) ε
    let T := (extChartAt I x₀).target
    let S := d.surface ×ˢ T
    let W := (closedDisc ∩ U) ×ˢ T
    let read (q : (ℝ × ℂ) × (ℂ × E)) := (q.1, q.2.1)
    let Fmodel (q : (ℝ × ℂ) × (ℂ × E)) := g (angularGauge (read q), q.2.2)
    have hzero : (0 : ℝ × ℂ) ∈ P := mem_closedBall_self hε.le
    have hUs : closedDisc ∩ U ⊆ d.surface := by
      intro z hz
      have hzPair : ((0 : ℝ × ℂ), z) ∈ P ×ˢ (closedDisc ∩ U) := ⟨hzero, hz⟩
      simpa only [angularGauge_zero] using hFs (hmap hzPair)
    have hW : W = S ∩ (Prod.fst ⁻¹' U) := by
      ext p
      exact ⟨fun h ↦ ⟨⟨hUs h.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩⟩
    have hKW : K ⊆ W := fun p hp ↦ ⟨⟨(hKS hp).1.1, hZU ⟨p, hp, rfl⟩⟩, (hKS hp).2⟩
    have hDeriv (v : ℂ × E → G) {p : ℂ × E} (hp : p ∈ K) :
        iteratedFDerivWithin ℝ r v W p = iteratedFDerivWithin ℝ r v S p := by
      rw [hW]
      exact iteratedFDerivWithin_inter_open (hU.preimage continuous_fst) (hKW hp).1.2
    have hUniqueW : UniqueDiffOn ℝ W :=
      (DiscAutomorphism.uniqueDiffOn_closedDisc.inter hU).prod (uniqueDiffOn_extChartAt_target x₀)
    have hread : ContDiff ℝ ∞ read := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hGauge : ContDiffOn ℝ ∞ angularGauge (P ×ˢ closedDisc) := fun _ hq ↦
      (angularGauge_smooth (angularGauge_param_lt_one hε' hq.1) hq.2).contDiffWithinAt
    have hreadMap : MapsTo read (P ×ˢ W) (P ×ˢ closedDisc) := fun _ hq ↦ ⟨hq.1, hq.2.1.1⟩
    have hmap' : MapsTo (fun q : (ℝ × ℂ) × (ℂ × E) ↦ (angularGauge (read q), q.2.2))
        (P ×ˢ W) S := fun _ hq ↦ ⟨hFs (hmap ⟨hq.1, hq.2.1⟩), hq.2.2⟩
    have hSmooth : ContDiffOn ℝ ∞ Fmodel (P ×ˢ W) :=
      hg.comp ((hGauge.comp hread.contDiffOn hreadMap).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffOn) hmap'
    have hunif := spatialJets_tendstoUniformlyOn_of_joint (s := a) (a := 0) (G := Fmodel)
      isOpen_ball (mem_ball_self hε) ha hUniqueW hK hKW
      (hSmooth.mono (prod_mono ball_subset_closedBall Subset.rfl)) r
    have h_in : ∀ᶠ k in atTop, a k ∈ P :=
      (ha.eventually (ball_mem_nhds 0 hε)).mono (fun _ hk ↦ ball_subset_closedBall hk)
    refine (hunif.congr ?_).congr_right ?_
    · filter_upwards [h_in, hcanon F hF hFs] with k hk hc p hp
      have heq : EqOn (fun q ↦ Fmodel (a k, q))
          (fun q : ℂ × E ↦ f k ((φ k).toFun q.1, q.2)) W := by
        intro q hq
        let ρ := (φ k).trans (ψ k).symm
        have hf : ρ.toFun q.1 = angularGauge (a k, q.1) := hformula k hq.1.1
        have hρ : ρ.toFun q.1 ∈ F := by
          rw [hf]
          exact hmap ⟨hk, hq.1⟩
        have hcomp : (ψ k).toFun (ρ.toFun q.1) = (φ k).toFun q.1 :=
          (ψ k).inverse.2 ((φ k).mapsTo_closed hq.1.1)
        change g (angularGauge (a k, q.1), q.2) = f k ((φ k).toFun q.1, q.2)
        rw [← hf, ← hc (show (ρ.toFun q.1, q.2) ∈ F ×ˢ T from ⟨hρ, hq.2⟩)]
        exact congrArg (fun z ↦ f k (z, q.2)) hcomp
      change iteratedFDerivWithin ℝ r (fun q ↦ Fmodel (a k, q)) W p = _
      rw [iteratedFDerivWithin_congr heq (hKW hp) r, hDeriv _ hp]
    · intro p hp
      have heq : EqOn (fun q ↦ Fmodel (0, q)) g W := by
        intro q _
        change g (angularGauge (0, q.1), q.2) = g q
        rw [angularGauge_zero]
      change iteratedFDerivWithin ℝ r (fun q ↦ Fmodel (0, q)) W p = _
      rw [iteratedFDerivWithin_congr heq (hKW hp) r, hDeriv _ hp]
  · rw [not_nonempty_iff_eq_empty.mp hKne]
    exact tendstoUniformlyOn_empty

/-- Exact canonical agreement on each compact component subset implies the literal V4 structure
jet convergence for every rescaling realizing the same stable component and cluster map. -/
theorem componentStructure_tendsto_of_compact_agreement {n m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (ψ φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hψ : ComponentLimit X Y ds d ψ π) (hφ : ComponentLimit X Y ds d φ π)
    (hcanon : ∀ F : Set ℂ, IsCompact F → F ⊆ d.surface → ∀ᶠ k in atTop,
      ∀ z ∈ F, (D.polygonData (n + 1) X (ds k)).complexStructure ((ψ k).toFun z) =
        (D.polygonData (m + 1) Y d).complexStructure z)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (componentStructure D X (ds k) (φ k) x₀) (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r (componentStructure D Y d DiscAutomorphism.refl x₀)
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  refine componentModel_tendsto_of_compact_agreement hm X Y ds d ψ φ π hψ hφ x₀ K hK hKS r
    (componentStructure D Y d DiscAutomorphism.refl x₀)
    (polygonStructure_contDiffOn_inTangentCoordinates (D.polygonData (m + 1) Y d) x₀)
    (fun k ↦ componentStructure D X (ds k) DiscAutomorphism.refl x₀) ?_
  intro F hF hFs
  filter_upwards [hcanon F hF hFs] with k hc p hp
  simp only [componentStructure, DiscAutomorphism.refl, id_eq, hc p.1 hp.1]

end JainFirst.Floer.V4

