module

public import JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.TrianglePlumbing
import all JainFirst.Floer.V4.RelativeRescaling
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
Reflecting the three marked limits would force a bounded disc-automorphism
coefficient to diverge. Thus the cluster map is the identity, and the actual
triangle normalizer gives the zero-parameter chart of each representative.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

private theorem normTriangle_puncture_zero : normalizedTriangle.puncture 0 = 1 := by
  change Complex.exp (((0 : ℝ) : ℂ) * I) = _
  simp

private theorem normTriangle_puncture_mul : normalizedTriangle.puncture 1 *
    normalizedTriangle.puncture 2 = 1 := by
  change Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I) *
    Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * I) = _
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show 2 * Real.pi / 3 + 4 * Real.pi / 3 = 2 * Real.pi by ring]
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I

/-- Disk automorphisms cannot have a reflected ordered triangle as the limit of
their images of the canonical marked triangle. The interpolation determinant
would vanish while the numerator of the bounded Blaschke parameter stays nonzero. -/
theorem not_tendsto_reflected_normalizedTriangle (f : ℕ → DiscAutomorphism)
    (h₀ : Tendsto (fun k ↦ (f k).toFun (normalizedTriangle.puncture 0))
      atTop (𝓝 (normalizedTriangle.puncture 0)))
    (h₁ : Tendsto (fun k ↦ (f k).toFun (normalizedTriangle.puncture 1))
      atTop (𝓝 (normalizedTriangle.puncture 2)))
    (h₂ : Tendsto (fun k ↦ (f k).toFun (normalizedTriangle.puncture 2))
      atTop (𝓝 (normalizedTriangle.puncture 1))) : False := by
  let p := normalizedTriangle.puncture
  let y (k : ℕ) (i : Fin 3) := (f k).toFun (p i)
  let dx (i : Fin 3) := p i - p 0
  let dy (k : ℕ) (i : Fin 3) := y k i - y k 0
  let dxy (k : ℕ) (i : Fin 3) := p i * y k i - p 0 * y k 0
  let det (k : ℕ) := dx 1 * dxy k 2 - dx 2 * dxy k 1
  let num (k : ℕ) := dx 1 * dy k 2 - dx 2 * dy k 1
  choose c a ha hform using fun k ↦ Floer.V4.exists_fractionalLinear (f k)
  let b (k : ℕ) := (starRingEnd ℂ) (a k)
  have hpcl (i : Fin 3) : p i ∈ closedDisc :=
    sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary i)
  have hrow (k : ℕ) (i : Fin 3) :
      c k * p i - c k * a k + b k * (p i * y k i) = y k i := by
    have hden : 1 - b k * p i ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.1 (hpcl i)) (ha k)
    have hdiv : c k * (p i - a k) / (1 - b k * p i) = y k i := by
      simpa only [Floer.V4.fractionalLinear, mul_div_assoc, b, y] using (hform k (hpcl i)).symm
    linear_combination (div_eq_iff hden).1 hdiv
  have hdiff (k : ℕ) (i : Fin 3) :
      c k * dx i + b k * dxy k i = dy k i := by
    dsimp only [dx, dy, dxy]
    linear_combination hrow k i - hrow k 0
  have hnumEq (k : ℕ) : b k * det k = num k := by
    dsimp only [det, num]
    linear_combination dx 1 * hdiff k 2 - dx 2 * hdiff k 1
  have hp0 : p 0 = 1 := normTriangle_puncture_zero
  have hp12 : p 1 * p 2 = 1 := normTriangle_puncture_mul
  have hmul (i j : Fin 3) (h : Tendsto (fun k ↦ y k i) atTop (𝓝 (p j)))
      (he : p i * p j = 1) : Tendsto (fun k ↦ p i * y k i) atTop (𝓝 1) := by
    simpa only [he] using (tendsto_const_nhds (x := p i)).mul h
  have hm0 := hmul 0 0 h₀ (by rw [hp0, one_mul])
  have hm1 := hmul 1 2 h₁ hp12
  have hm2 := hmul 2 1 h₂ (by rw [mul_comm, hp12])
  have hxy1 : Tendsto (fun k ↦ dxy k 1) atTop (𝓝 0) := by
    simpa only [sub_self] using hm1.sub hm0
  have hxy2 : Tendsto (fun k ↦ dxy k 2) atTop (𝓝 0) := by
    simpa only [sub_self] using hm2.sub hm0
  have hdet : Tendsto det atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self] using
      ((tendsto_const_nhds (x := dx 1)).mul hxy2).sub
        ((tendsto_const_nhds (x := dx 2)).mul hxy1)
  have hzero : Tendsto (fun k ↦ b k * det k) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k ↦ ?_) (show Tendsto (fun k ↦ ‖det k‖) atTop (𝓝 0) from
      by simpa only [norm_zero] using hdet.norm)
    dsimp only [b]
    rw [norm_mul, norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha k).le
  have hdy1 : Tendsto (fun k ↦ dy k 1) atTop (𝓝 (dx 2)) := h₁.sub h₀
  have hdy2 : Tendsto (fun k ↦ dy k 2) atTop (𝓝 (dx 1)) := h₂.sub h₀
  have hnum : Tendsto num atTop (𝓝 (dx 1 * dx 1 - dx 2 * dx 2)) :=
    ((tendsto_const_nhds (x := dx 1)).mul hdy2).sub
      ((tendsto_const_nhds (x := dx 2)).mul hdy1)
  have heq : dx 1 * dx 1 - dx 2 * dx 2 = 0 :=
    tendsto_nhds_unique hnum (hzero.congr hnumEq)
  have hfactor : dx 1 * dx 1 - dx 2 * dx 2 =
      -(p 1 - p 2) * (p 1 - 1) * (p 2 - 1) := by
    dsimp only [dx]
    rw [hp0]
    linear_combination (p 1 - p 2) * hp12
  have hp_ne (i j : Fin 3) (hij : i ≠ j) : p i - p j ≠ 0 :=
    sub_ne_zero.mpr ((Floer.V4.polygonDomain_puncture_injective normalizedTriangle).ne hij)
  have hne₁ : p 1 - 1 ≠ 0 := hp0 ▸ hp_ne 1 0 (by decide)
  have hne₂ : p 2 - 1 ≠ 0 := hp0 ▸ hp_ne 2 0 (by decide)
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hp_ne 1 2 (by decide))) hne₁) hne₂
    (hfactor ▸ heq)

/-- For triangles the abstract cluster map in a conformal component limit is
the identity. This follows from genuine disk automorphisms and the labels need
not distinguish the two input sides. -/
theorem triangle_componentLimit_cluster_eq_id {O : Type}
    (X Y : Fin 3 → O) (ds : ℕ → PolygonDomain 2) (d : PolygonDomain 2)
    (φ : ℕ → DiscAutomorphism) (π : Fin 3 → Fin 3)
    (hφ : Floer.V4.ComponentLimit X Y ds d φ π)
    (hds : ∀ k, ds k ∈ NormalizedDomain 2) : π = id := by
  have hp0 : π 0 = 0 := hφ.2.1
  have hinj : Injective π := Finite.injective_iff_surjective.mpr hφ.1
  have hcases (i : Fin 3) (hi : i ≠ 0) : π i = 1 ∨ π i = 2 := by
    have hne : π i ≠ 0 := fun h ↦ hi (hinj (h.trans hp0.symm))
    have hv : (π i).val ≠ 0 := fun h ↦ hne (Fin.ext h)
    have hb := (π i).isLt
    rcases (show (π i).val = 1 ∨ (π i).val = 2 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hne : π 1 ≠ π 2 := hinj.ne (by decide)
  rcases hcases 1 (by decide) with hp1 | hp1
  · have hp2 : π 2 = 2 :=
      (hcases 2 (by decide)).resolve_left (fun h ↦ hne (hp1.trans h.symm))
    funext i
    fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  · have hp2 : π 2 = 1 :=
      (hcases 2 (by decide)).resolve_right (fun h ↦ hne (hp1.trans h.symm))
    let f (k : ℕ) := (φ k).symm.trans (triangleNormalizer d)
    have hconst (k : ℕ) : ds k = normalizedTriangle := eq_normalizedTriangle (hds k)
    have hlim (i : Fin 3) : Tendsto (fun k ↦ (f k).toFun (normalizedTriangle.puncture i))
        atTop (𝓝 (normalizedTriangle.puncture (π i))) := by
      have hpre : Tendsto (fun k ↦ (φ k).invFun (normalizedTriangle.puncture i))
          atTop (𝓝 (d.puncture (π i))) := by
        simpa only [hconst] using hφ.2.2.1 i
      have hclosed (k : ℕ) : (φ k).invFun (normalizedTriangle.puncture i) ∈ closedDisc :=
        (φ k).mapsTo_closed_inv (sphere_subset_closedBall
          (normalizedTriangle.puncture_mem_discBoundary i))
      have hwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpre
        (Eventually.of_forall hclosed)
      have hc : ContinuousWithinAt (triangleNormalizer d).toFun closedDisc (d.puncture (π i)) :=
        (triangleNormalizer d).continuous _
          (sphere_subset_closedBall (d.puncture_mem_discBoundary (π i)))
      simpa only [f, DiscAutomorphism.trans, DiscAutomorphism.symm, Function.comp_def,
        triangleNormalizer_puncture] using hc.tendsto.comp hwithin
    exact (not_tendsto_reflected_normalizedTriangle f
      (by simpa only [hp0] using hlim 0)
      (by simpa only [hp1] using hlim 1)
      (by simpa only [hp2] using hlim 2)).elim

/-- The zero-parameter chart for an arbitrary representative of the triangle.
The supplied thin region is independent of the conformal coordinates. -/
def triangleComponentSewingPatch {O : Type} (X Y : Fin 3 → O) (d : PolygonDomain 2)
    (thin : Set ℂ) : SewingPatch O 0 0 2 2 where
  parentLabels := X
  componentLabels := Y
  parentDomain _ := normalizedTriangle
  componentDomain _ := d
  region := univ ×ˢ d.surface
  thin := univ ×ˢ thin
  embed _ := (triangleNormalizer d).toFun

/-- The actual chart of the chosen representative has the dimension, source
and closure properties of the repaired plumbing predicate. -/
theorem triangleComponentSewingPatch_coordinates {O : Type} (X Y : Fin 3 → O)
    (d : PolygonDomain 2) (thin : Set ℂ) :
    (0 : ℕ) + 0 = 2 - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters 0 0) (NormalizedDomain 2),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧
          (triangleComponentSewingPatch X Y d thin).parentDomain p = (e p).val) ∧
        ∀ p z, (p, z) ∈ (triangleComponentSewingPatch X Y d thin).region →
          (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source := by
  obtain ⟨hzero, e, hsource, hparent, _⟩ := triangleSewingPatch_coordinates X thin
  refine ⟨hzero, e, hsource, ?_, ?_⟩
  · intro p hp
    exact ⟨(hparent p hp).1, (eq_normalizedTriangle (e p).property).symm⟩
  · intro p _ _ _
    apply subset_closure
    rw [hsource]
    exact fun i ↦ Fin.elim0 i

/-- An arbitrary limiting triangle is covered by its actual zero-parameter
patch, with exact parent recovery and smooth relative rescaling on every compact
subset of the limiting surface. This is the triangle-to-triangle coverage case. -/
theorem triangleComponentSewingPatch_recovers {O : Type}
    (X Y : Fin 3 → O) (ds : ℕ → PolygonDomain 2) (d : PolygonDomain 2)
    (φ : ℕ → DiscAutomorphism) (π : Fin 3 → Fin 3) (thin : Set ℂ)
    (hφ : Floer.V4.ComponentLimit X Y ds d φ π)
    (hds : ∀ k, ds k ∈ NormalizedDomain 2) :
    ∃ (params : ℕ → SewingParameters 0 0) (ψ : ℕ → DiscAutomorphism),
      let C := triangleComponentSewingPatch X Y d thin
      C.parentLabels = X ∧ C.componentLabels = Y ∧
      (∀ᶠ k in atTop, SewingPositive (params k) ∧ C.parentDomain (params k) = ds k) ∧
      Tendsto (fun k ↦ C.componentDomain (params k)) atTop (𝓝 d) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
        (∀ᶠ k in atTop, ∀ z ∈ K,
          (params k, z) ∈ C.region ∧ C.embed (params k) z = (ψ k).toFun z) ∧
        ∀ r : ℕ, TendstoUniformlyOn
          (fun k ↦ iteratedFDerivWithin ℝ r ((φ k).invFun ∘ (ψ k).toFun) d.surface)
          (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K := by
  have hπ := triangle_componentLimit_cluster_eq_id X Y ds d φ π hφ hds
  have hconst (k : ℕ) : ds k = normalizedTriangle := eq_normalizedTriangle (hds k)
  refine ⟨fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0), fun _ ↦ triangleNormalizer d, rfl, rfl,
    Eventually.of_forall (fun k ↦ ⟨fun i ↦ Fin.elim0 i, (hconst k).symm⟩),
    tendsto_const_nhds, ?_⟩
  intro K hK hKS
  refine ⟨Eventually.of_forall (fun _ z hz ↦ ⟨⟨mem_univ _, hKS hz⟩, rfl⟩), ?_⟩
  intro r
  let f (k : ℕ) := (triangleNormalizer d).trans (φ k).symm
  let y (k : ℕ) (i : Fin 3) := (φ k).invFun (normalizedTriangle.puncture i)
  have hy (i : Fin 3) : Tendsto (fun k ↦ y k i) atTop (𝓝 (d.puncture i)) := by
    simpa only [y, hconst, hπ, id_eq] using hφ.2.2.1 i
  have hmatch (k : ℕ) (i : Fin 3) : (f k).toFun (d.puncture i) = y k i := by
    change (φ k).invFun ((triangleNormalizer d).toFun (d.puncture i)) = _
    rw [triangleNormalizer_puncture]
  exact Floer.V4.discAutomorphism_tendsto_jets_of_three_matches (S := d.surface)
    f (fun _ ↦ d.puncture) y d.puncture
    (Floer.V4.polygonDomain_puncture_injective d) (fun _ ↦ tendsto_const_nhds) hy
    (fun _ i ↦ sphere_subset_closedBall (d.puncture_mem_discBoundary i)) hmatch
    (fun _ hz ↦ hz.1) d.uniqueDiffOn_surface hK hKS r


end JainFirst.NativeInterface.V2
