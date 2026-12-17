module

public import JainFirst.LagrangianBoundaryDarboux
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Darboux coordinates for a transverse pair of Lagrangians

In Darboux coordinates for the first Lagrangian, the second is a graph over the
imaginary coordinate. Its Lagrangian condition makes the graph derivative symmetric.
The shear taking the graph to its tangent plane preserves the form and has identity
derivative at the origin, keeping the normalization of the almost complex structure.
-/

public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace JainFirst

private abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev coords (n : ℕ) : BoundaryCoordinates n ≃L[ℝ] R n × R n :=
  WithLp.prodContinuousLinearEquiv 2 ℝ _ _

private abbrev realPart (n : ℕ) : BoundaryCoordinates n →L[ℝ] R n :=
  (ContinuousLinearMap.fst ℝ _ _).comp (coords n).toContinuousLinearMap

private abbrev imagPart (n : ℕ) : BoundaryCoordinates n →L[ℝ] R n :=
  (ContinuousLinearMap.snd ℝ _ _).comp (coords n).toContinuousLinearMap

/-- The standard symplectic form on the Euclidean model for strip-end coordinates. -/
def stripEndSymplecticForm (n : ℕ) : SymplecticForm (BoundaryCoordinates n) :=
  (stdSymplecticForm (V := R n)).transport (coords n).symm.toLinearEquiv

/-- In real and imaginary components, the standard form pairs the opposite components. -/
theorem stripEndSymplecticForm_apply {n : ℕ} (v w : BoundaryCoordinates n) :
    stripEndSymplecticForm n v w =
      ⟪v.ofLp.1, w.ofLp.2⟫_ℝ - ⟪v.ofLp.2, w.ofLp.1⟫_ℝ := by
  simp [stripEndSymplecticForm, stdSymplecticForm_apply]

/-- The standard form and complex structure induce the Euclidean inner product. -/
theorem stripEndSymplecticForm_eq_neg_inner {n : ℕ} (v w : BoundaryCoordinates n) :
    stripEndSymplecticForm n v w = -⟪v, boundaryStandardComplex n w⟫_ℝ := by
  rw [stripEndSymplecticForm_apply, WithLp.prod_inner_apply, boundaryStandardComplex_ofLp]
  simp
  ring

variable {E F₀ F₁ H H₀ H₁ M N₀ N₁ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

private theorem finrank_real_plane (n : ℕ) : finrank ℝ (boundaryPlane n) = n := by
  let f : R n ≃ₗ[ℝ] boundaryPlane n :=
    { toFun := fun a ↦ ⟨(coords n).symm (a, 0), by rw [mem_boundaryPlane]; rfl⟩
      invFun := fun a ↦ (a : BoundaryCoordinates n).ofLp.1
      left_inv := fun _ ↦ rfl
      right_inv := fun a ↦ Subtype.ext (WithLp.ofLp_injective 2
        (Prod.ext rfl (mem_boundaryPlane.mp a.2).symm))
      map_add' := fun a b ↦ Subtype.ext (by
        change (coords n).symm (a + b, 0) = (coords n).symm (a, 0) + (coords n).symm (b, 0)
        rw [← map_add]
        simp)
      map_smul' := fun a b ↦ Subtype.ext (by
        change (coords n).symm (a • b, 0) = a • (coords n).symm (b, 0)
        rw [← map_smul]
        simp) }
  rw [← f.finrank_eq]
  simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] [I.Boundaryless] [I₀.Boundaryless]
  [IsManifold I ∞ M] [IsManifold I₀ ∞ N₀] in
private theorem range_chart_mfderiv_eq_real_plane {n : ℕ} (hn : n = finrank ℝ F₀)
    {i : N₀ → M} (hi : IsSmoothEmbedding I₀ I ∞ i) {p : N₀}
    {χ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞}
    (hp : i p ∈ χ.source)
    (hreal : χ.toOpenPartialHomeomorph.IsImage (range i) (boundaryPlane n)) :
    LinearMap.range (mfderiv I₀ 𝓘(ℝ, BoundaryCoordinates n) (χ ∘ i) p).toLinearMap =
      boundaryPlane n := by
  let V := BoundaryCoordinates n
  let : FiniteDimensional ℝ V := (coords n).symm.toLinearEquiv.finiteDimensional
  let A : F₀ →L[ℝ] V := mfderiv I₀ 𝓘(ℝ, V) (χ ∘ i) p
  have hi' := (hi.isImmersion.contMDiff p).mdifferentiableAt (by simp)
  have hχ := χ.mdifferentiableAt (by simp) hp
  have hA : A = (mfderiv I 𝓘(ℝ, V) χ (i p)).comp (mfderiv I₀ I i p) :=
    mfderiv_comp p hχ hi'
  have hEq : (imagPart n ∘ (χ ∘ i) : N₀ → R n) =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [hi'.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hp)] with q hq
    exact mem_boundaryPlane.mp ((hreal hq).mpr (mem_range_self q))
  have h := hEq.mfderiv_eq (I := I₀) (I' := 𝓘(ℝ, R n))
  rw [mfderiv_comp p (imagPart n).differentiableAt.mdifferentiableAt (hχ.comp p hi'),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, mfderiv_const] at h
  change LinearMap.range A.toLinearMap = boundaryPlane n
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨a, rfl⟩
    exact mem_boundaryPlane.mpr (DFunLike.congr_fun h a)
  · have hinj : Injective A := hA ▸ (χ.isInvertible_mfderiv (by simp) hp).injective.comp
      (hi.isImmersion.mfderiv_injective (by simp) p)
    rw [finrank_real_plane, LinearMap.finrank_range_of_inj hinj, hn]

private theorem hasFDerivAt_graph {n : ℕ} {g : R n → R n} {b : R n} {D : R n →L[ℝ] R n}
    (hg : HasFDerivAt g D b) :
    HasFDerivAt (fun t ↦ (coords n).symm (g t, t))
      ((coords n).symm.toContinuousLinearMap.comp
        (D.prod (ContinuousLinearMap.id ℝ (R n)))) b :=
  (coords n).symm.hasFDerivAt.comp b (hg.prodMk (hasFDerivAt_id b))

private theorem hasFDerivAt_shear {n : ℕ} {g : R n → R n}
    {D : R n →L[ℝ] R n} {z : BoundaryCoordinates n}
    (hg : HasFDerivAt g D z.ofLp.2) :
    HasFDerivAt (fun w : BoundaryCoordinates n ↦ (coords n).symm (w.ofLp.1 + g w.ofLp.2, w.ofLp.2))
      ((coords n).symm.toContinuousLinearMap.comp
        (((realPart n) + D.comp (imagPart n)).prod (imagPart n))) z :=
  (coords n).symm.hasFDerivAt.comp z
    (((realPart n).hasFDerivAt.add (hg.comp z (imagPart n).hasFDerivAt)).prodMk
      (imagPart n).hasFDerivAt)

/-- Two transverse Lagrangian embeddings through one point have a common centered Darboux chart.
The first Lagrangian becomes the real plane, the second becomes a disjoint linear plane,
and the pushed-forward compatible structure is standard at the center. -/
theorem exists_stripEndDarbouxChart {form : SmoothTwoForm I M}
    (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M} (hJ : form.Compatible J)
    {i₀ : N₀ → M} {i₁ : N₁ → M} (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ i₁) {p : N₀} {q : N₁}
    (hx : i₀ p = i₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap)) :
    let n := finrank ℝ F₀
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
      (P : Submodule ℝ (BoundaryCoordinates n)),
      i₀ p ∈ ψ.source ∧ ψ (i₀ p) = 0 ∧ Disjoint (boundaryPlane n) P ∧
      (stripEndSymplecticForm n).IsIsotropic (boundaryPlane n) ∧
      (stripEndSymplecticForm n).IsIsotropic P ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₀) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₁) P ∧
      (∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
        form.eval₂ y v w = stripEndSymplecticForm n (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y v)
          (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y w)) ∧
      J.chartPushforward ψ.toOpenPartialHomeomorph 0 = boundaryStandardComplex n := by
  classical
  let n := finrank ℝ F₀
  let V := BoundaryCoordinates n
  let X := R n
  let x := i₀ p
  change ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (P : Submodule ℝ V), _
  obtain ⟨χ, hxχ, hχ₀, hχL, hχform, hχJ⟩ :=
    exists_lagrangianBoundaryStandardDarbouxChart hω hJ hL₀ p
  have hchart (y : M) (hy : y ∈ χ.source) (v w : TangentSpace I y) :
      form.eval₂ y v w =
        stripEndSymplecticForm n (mfderiv I 𝓘(ℝ, V) χ y v) (mfderiv I 𝓘(ℝ, V) χ y w) := by
    exact (boundaryChartForm_apply_mfderiv form χ hy v w).symm.trans
      ((hχform _ (χ.map_source hy) _ _).trans (stripEndSymplecticForm_apply _ _).symm)
  let f : N₁ → V := χ ∘ i₁
  let π : N₁ → X := imagPart n ∘ f
  let B : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) χ x
  let A₀ : F₀ →L[ℝ] E := mfderiv I₀ I i₀ p
  let A₁ : F₁ →L[ℝ] E := mfderiv I₁ I i₁ q
  have hB : B.IsInvertible := χ.isInvertible_mfderiv (by simp) hxχ
  change IsCompl (LinearMap.range A₀.toLinearMap) (LinearMap.range A₁.toLinearMap) at htrans
  have hA₀ : LinearMap.range (B.comp A₀).toLinearMap = boundaryPlane n := by
    have hD : (mfderiv I₀ 𝓘(ℝ, V) (χ ∘ i₀) p : F₀ →L[ℝ] V) = B.comp A₀ :=
      mfderiv_comp p (χ.mdifferentiableAt (by simp) hxχ)
        ((hL₀.isImmersion.contMDiff p).mdifferentiableAt (by simp))
    rw [← hD]
    exact range_chart_mfderiv_eq_real_plane rfl hL₀.isSmoothEmbedding hxχ hχL
  have hπq : π q = 0 := by
    change (χ (i₁ q)).ofLp.2 = 0
    rw [← hx, hχ₀]
    rfl
  have hπD : mfderiv I₁ 𝓘(ℝ, X) π q = (imagPart n).comp (B.comp A₁) := by
    have hχ' := χ.mdifferentiableAt (by simp) (hx ▸ hxχ)
    have hi' := (hL₁.isImmersion.contMDiff q).mdifferentiableAt (by simp)
    rw [show π = _ from rfl, mfderiv_comp q (imagPart n).differentiableAt.mdifferentiableAt
      (hχ'.comp q hi'), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    change _ ∘L mfderiv I₁ 𝓘(ℝ, V) (χ ∘ i₁) q = _
    rw [mfderiv_comp q hχ' hi', ← hx]
    ext v
    rfl
  have hπinj : Injective (mfderiv I₁ 𝓘(ℝ, X) π q) := by
    rw [hπD]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨w, hw⟩ : B (A₁ v) ∈ LinearMap.range (B.comp A₀).toLinearMap :=
      hA₀.symm ▸ mem_boundaryPlane.mpr hv
    have hv₀ := hB.injective hw
    have hv₁ := Submodule.disjoint_def.mp htrans.disjoint (A₁ v) ⟨w, hv₀⟩ ⟨v, rfl⟩
    apply hL₁.isImmersion.mfderiv_injective (by simp) q
    rw [map_zero]
    exact hv₁
  have hπsurj : Surjective (mfderiv I₁ 𝓘(ℝ, X) π q) := by
    rw [hπD]
    intro z
    obtain ⟨w, hw⟩ := hB.surjective ((coords n).symm (0, z))
    have hw' : w ∈ LinearMap.range A₀.toLinearMap ⊔ LinearMap.range A₁.toLinearMap :=
      by rw [htrans.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw'
    refine ⟨v, ?_⟩
    have hu : B (A₀ u) ∈ boundaryPlane n := hA₀ ▸ ⟨u, rfl⟩
    change imagPart n (B (A₁ v)) = z
    have h : imagPart n (B (A₀ u + A₁ v)) = z := congrArg (imagPart n) hw
    rw [map_add, map_add, show imagPart n (B (A₀ u)) = 0 from mem_boundaryPlane.mp hu,
      zero_add] at h
    exact h
  let e := (LinearEquiv.ofBijective (mfderiv I₁ 𝓘(ℝ, X) π q).toLinearMap
    ⟨hπinj, hπsurj⟩).toContinuousLinearEquiv
  let U := i₁ ⁻¹' χ.source
  have hU : IsOpen U := χ.open_source.preimage hL₁.isImmersion.contMDiff.continuous
  have hqU : q ∈ U := by change i₁ q ∈ χ.source; rwa [← hx]
  have hloc : IsLocalDiffeomorphAt I₁ 𝓘(ℝ, X) ∞ π q :=
    isLocalDiffeomorphAt_of_mfderiv_eq
      ((imagPart n).contDiff.contMDiff.comp_contMDiffOn
        (χ.contMDiffOn.comp hL₁.isImmersion.contMDiff.contMDiffOn (fun _ h ↦ h)))
      hU hqU BoundarylessManifold.isInteriorPoint (by simp) (e := e) rfl
  obtain ⟨η, hqη, hη⟩ := hloc
  let η' := η.restrOpen U hU
  have hqη' : q ∈ η'.source := by rw [PartialDiffeomorph.restrOpen_source]; exact ⟨hqη, hqU⟩
  have hη'U : η'.source ⊆ U := by rw [PartialDiffeomorph.restrOpen_source]; exact inter_subset_right
  have hη' (y : N₁) (hy : y ∈ η'.source) : π y = η' y := by
    rw [η.coe_restrOpen hU]
    exact hη ((show y ∈ η.source ∩ U by
      rwa [← PartialDiffeomorph.restrOpen_source]) : y ∈ η.source ∩ U).1
  have hη'₀ : η' q = 0 := (hη' q hqη').symm.trans hπq
  have h₀ : (0 : X) ∈ η'.target := hη'₀ ▸ η'.map_source hqη'
  let g : X → X := fun b ↦ realPart n (f (η'.symm b))
  have hg : ContDiffOn ℝ ∞ g η'.target := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (realPart n).contDiff.contMDiff.comp_contMDiffOn
      ((χ.contMDiffOn.comp hL₁.isImmersion.contMDiff.contMDiffOn (fun _ h ↦ hη'U h)).comp
        η'.symm.contMDiffOn (fun _ h ↦ η'.map_target h))
  have hgraph (b : X) (hb : b ∈ η'.target) : f (η'.symm b) = (coords n).symm (g b, b) := by
    apply (coords n).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext rfl ((hη' _ (η'.map_target hb)).trans (η'.right_inv hb))
  have hg₀ : g 0 = 0 := by
    have h : (η'.symm : X → N₁) (η' q) = q := η'.left_inv hqη'
    rw [hη'₀] at h
    change (χ (i₁ (η'.symm 0))).ofLp.1 = 0
    rw [h, ← hx, hχ₀]
    rfl
  have hsym (b : X) (hb : b ∈ η'.target) (v w : X) :
      ⟪fderiv ℝ g b v, w⟫_ℝ = ⟪v, fderiv ℝ g b w⟫_ℝ := by
    let D := fderiv ℝ g b
    let y := η'.symm b
    have hy : i₁ y ∈ χ.source := hη'U (η'.map_target hb)
    have h := hasFDerivAt_graph
      ((hg.contDiffAt (η'.open_target.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt
    have heq : f ∘ η'.symm =ᶠ[𝓝 b] fun t ↦ (coords n).symm (g t, t) := by
      filter_upwards [η'.open_target.mem_nhds hb] with t ht using hgraph t ht
    have h' := (h.congr_of_eventuallyEq heq).hasMFDerivAt
    have hηd := (η'.symm.mdifferentiableAt (by simp) hb).hasMFDerivAt
    have hid := ((hL₁.isImmersion.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt
    have hχd := (χ.mdifferentiableAt (by simp) hy).hasMFDerivAt
    have hchain := hχd.comp b (hid.comp b hηd)
    have hd (v : X) : (coords n).symm (D v, v) =
        mfderiv I 𝓘(ℝ, V) χ (i₁ y)
          (mfderiv I₁ I i₁ y (mfderiv 𝓘(ℝ, X) I₁ η'.symm b v)) := by
      have hh := h'.mfderiv.symm.trans hchain.mfderiv
      exact DFunLike.congr_fun hh (show TangentSpace 𝓘(ℝ, X) b from v)
    let a (v : X) := mfderiv 𝓘(ℝ, X) I₁ η'.symm b v
    let t (v : X) := mfderiv I₁ I i₁ y (a v)
    have hz : form.eval₂ (i₁ y) (t v) (t w) = 0 :=
      SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp
        hL₁.isLagrangianMap.isIsotropicMap y (a v) (a w)
    have hzero : stripEndSymplecticForm n ((coords n).symm (D v, v))
        ((coords n).symm (D w, w)) = 0 :=
      (congrArg₂ (fun v w : V ↦ stripEndSymplecticForm n v w) (hd v) (hd w)).trans
        ((hchart (i₁ y) hy (t v) (t w)).symm.trans hz)
    rw [stripEndSymplecticForm_apply] at hzero
    exact sub_eq_zero.mp hzero

  let D := fderiv ℝ g 0
  let A : X →L[ℝ] V :=
    (coords n).symm.toContinuousLinearMap.comp (D.prod (ContinuousLinearMap.id ℝ X))
  let P := LinearMap.range A.toLinearMap
  let k : X → X := fun b ↦ D b - g b
  have hk₀ : k 0 = 0 := by simp [k, hg₀]
  have hk : ContDiffOn ℝ ∞ k η'.target := D.contDiff.contDiffOn.sub hg
  have hkD {b : X} (hb : b ∈ η'.target) : fderiv ℝ k b = D - fderiv ℝ g b := by
    exact (D.hasFDerivAt.sub ((hg.contDiffAt (η'.open_target.mem_nhds hb)).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  let W : Set V := imagPart n ⁻¹' η'.target
  have hW : IsOpen W := η'.open_target.preimage (imagPart n).continuous
  have hc (b : X × X) : ((coords n).symm b).ofLp = b := (coords n).apply_symm_apply b
  let S : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ∞ :=
    { toPartialEquiv :=
        { toFun := fun z ↦ (coords n).symm (z.ofLp.1 + k z.ofLp.2, z.ofLp.2)
          invFun := fun z ↦ (coords n).symm (z.ofLp.1 - k z.ofLp.2, z.ofLp.2)
          source := W
          target := W
          map_source' := fun _ hz ↦ hz
          map_target' := fun _ hz ↦ hz
          left_inv' := fun z _ ↦ (coords n).injective (by
            simp [coords]
            exact Prod.ext rfl rfl)
          right_inv' := fun z _ ↦ (coords n).injective (by
            simp [coords]
            exact Prod.ext rfl rfl) }
      open_source := hW
      open_target := hW
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr <|
        (coords n).symm.contDiff.contDiffOn.comp
          (((realPart n).contDiff.contDiffOn.add (hk.comp (imagPart n).contDiff.contDiffOn
            (fun _ hz ↦ hz))).prodMk (imagPart n).contDiff.contDiffOn) (mapsTo_univ _ _)
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr <|
        (coords n).symm.contDiff.contDiffOn.comp
          (((realPart n).contDiff.contDiffOn.sub (hk.comp (imagPart n).contDiff.contDiffOn
            (fun _ hz ↦ hz))).prodMk (imagPart n).contDiff.contDiffOn) (mapsTo_univ _ _) }
  have hS₀ : S 0 = 0 := by
    change (coords n).symm (0 + k 0, 0) = 0
    simp [hk₀]
  have hSderiv (z : V) (hz : z ∈ S.source) (v : V) :
      (fderiv ℝ S z v).ofLp =
        (v.ofLp.1 + fderiv ℝ k z.ofLp.2 v.ofLp.2, v.ofLp.2) := by
    rw [(hasFDerivAt_shear ((hk.contDiffAt
      (η'.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  have hSform (z : V) (hz : z ∈ S.source) (v w : V) :
      stripEndSymplecticForm n (fderiv ℝ S z v) (fderiv ℝ S z w) =
        stripEndSymplecticForm n v w := by
    have hz' : z.ofLp.2 ∈ η'.target := hz
    rw [stripEndSymplecticForm_apply, stripEndSymplecticForm_apply, hSderiv z hz, hSderiv z hz,
      hkD hz']
    simp only [sub_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    dsimp only [D]
    rw [hsym _ h₀, hsym _ hz']
    ring
  have hSderiv₀ (v : V) : fderiv ℝ S 0 v = v := by
    apply WithLp.ofLp_injective 2
    rw [hSderiv 0 h₀]
    change (v.ofLp.1 + fderiv ℝ k (0 : X) v.ofLp.2, v.ofLp.2) = v.ofLp
    rw [hkD h₀, sub_self, zero_apply, add_zero]
  obtain ⟨O, hO, hxO, hOloc⟩ : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ i₁ ⁻¹' O = η'.source := by
    obtain ⟨O, hO, heq⟩ := hL₁.isEmbedding.isInducing.isOpen_iff.mp η'.open_source
    refine ⟨O, hO, ?_, heq⟩
    change i₀ p ∈ O
    rw [hx]
    exact (heq.symm ▸ hqη' : q ∈ i₁ ⁻¹' O)
  let ψ := (χ.trans S).restrOpen O hO
  have hψin {y : M} : y ∈ ψ.source ↔ (y ∈ χ.source ∧ χ y ∈ S.source) ∧ y ∈ O := by
    rw [PartialDiffeomorph.restrOpen_source, PartialDiffeomorph.trans_source]
    rfl
  have hψfun : (ψ : M → V) = S ∘ χ :=
    ((χ.trans S).coe_restrOpen hO).trans (by rw [PartialDiffeomorph.coe_trans])
  have hψ (y : M) : ψ y = S (χ y) := congrFun hψfun y
  have hxψ : x ∈ ψ.source := hψin.mpr ⟨⟨hxχ, hχ₀.symm ▸ h₀⟩, hxO⟩
  have hχx : χ x = 0 := hχ₀
  have hψ₀ : ψ x = 0 := by rw [hψ, hχx, hS₀]
  have hψD {y : M} (hy : y ∈ ψ.source) :
      mfderiv I 𝓘(ℝ, V) ψ y =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) S (χ y)).comp (mfderiv I 𝓘(ℝ, V) χ y) :=
    by rw [hψfun, mfderiv_comp y (S.mdifferentiableAt (by simp) (hψin.mp hy).1.2)
      (χ.mdifferentiableAt (by simp) (hψin.mp hy).1.1)]
  refine ⟨ψ, P, hxψ, hψ₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Submodule.disjoint_def.mpr
    rintro z hz ⟨b, rfl⟩
    have hb : b = 0 := mem_boundaryPlane.mp hz
    rw [hb, map_zero]
  · refine SymplecticForm.isIsotropic_iff.mpr fun v hv w hw ↦ ?_
    rw [stripEndSymplecticForm_apply, mem_boundaryPlane.mp hv, mem_boundaryPlane.mp hw]
    simp
  · refine SymplecticForm.isIsotropic_iff.mpr ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [stripEndSymplecticForm_apply]
    exact sub_eq_zero.mpr (hsym 0 h₀ a b)
  · intro y hy
    change ψ y ∈ boundaryPlane n ↔ y ∈ range i₀
    rw [mem_boundaryPlane, hψ]
    change ((coords n).symm (_, (χ y).ofLp.2)).ofLp.2 = 0 ↔ _
    rw [hc]
    change (χ y).ofLp.2 = 0 ↔ y ∈ range i₀
    have hh : χ y ∈ boundaryPlane n ↔ y ∈ range i₀ := hχL (hψin.mp hy).1.1
    exact mem_boundaryPlane.symm.trans hh
  · intro y hy
    have h := hψin.mp hy
    have hb : (χ y).ofLp.2 ∈ η'.target := h.1.2
    have hmem : ψ y ∈ P ↔ (χ y).ofLp.1 = g (χ y).ofLp.2 := by
      constructor
      · rintro ⟨b, hb'⟩
        have hpair := congrArg (coords n) hb'
        have hpair' : (D b, b) = ((χ y).ofLp.1 + k (χ y).ofLp.2, (χ y).ofLp.2) := by
          change (coords n) ((coords n).symm (D b, b)) = (coords n) (ψ y) at hpair
          rw [hψ] at hpair
          change _ = (coords n) ((coords n).symm (_, (χ y).ofLp.2)) at hpair
          rwa [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
            at hpair
        have hby := congrArg Prod.snd hpair'
        have hreal := congrArg Prod.fst hpair'
        simp only at hby hreal
        rw [hby] at hreal
        dsimp [k] at hreal
        apply eq_of_sub_eq_zero
        calc
          _ = (χ y).ofLp.1 + (D (χ y).ofLp.2 - g (χ y).ofLp.2) - D (χ y).ofLp.2 := by abel
          _ = 0 := sub_eq_zero.mpr hreal.symm
      · intro hg'
        refine ⟨(χ y).ofLp.2, ?_⟩
        change (coords n).symm (D (χ y).ofLp.2, (χ y).ofLp.2) = _
        rw [hψ]
        change _ = (coords n).symm ((χ y).ofLp.1 + k (χ y).ofLp.2, (χ y).ofLp.2)
        rw [hg']
        simp [k]
    change ψ y ∈ P ↔ y ∈ range i₁
    rw [hmem]
    constructor
    · intro hg'
      let z := η'.symm (χ y).ofLp.2
      have hz : z ∈ η'.source := η'.map_target hb
      refine ⟨z, χ.toOpenPartialHomeomorph.injOn (hη'U hz) h.1.1 ?_⟩
      change f z = χ y
      rw [hgraph _ hb, ← hg']
      rfl
    · rintro ⟨z, rfl⟩
      have hz : z ∈ η'.source := hOloc ▸ h.2
      have he := hη' z hz
      change (χ (i₁ z)).ofLp.2 = η' z at he
      change (χ (i₁ z)).ofLp.1 = (χ (i₁ (η'.symm (χ (i₁ z)).ofLp.2))).ofLp.1
      rw [he]
      exact congrArg (fun y : N₁ ↦ (χ (i₁ y)).ofLp.1) (η'.left_inv hz).symm
  · intro y hy v w
    rw [hψD hy, mfderiv_eq_fderiv]
    exact (hchart y (hψin.mp hy).1.1 v w).trans
      (hSform (χ y) (hψin.mp hy).1.2 _ _).symm
  · apply ContinuousLinearMap.ext
    intro v
    have key (c : E) : (mfderiv I 𝓘(ℝ, V) ψ x c : V) = B c := by
      have h := hψD hxψ
      rw [mfderiv_eq_fderiv] at h
      have h' : (mfderiv I 𝓘(ℝ, V) ψ x : E →L[ℝ] V) = (fderiv ℝ S (χ x)).comp B := h
      calc
        _ = fderiv ℝ S (χ x) (B c) := congrArg (fun L : E →L[ℝ] V ↦ L c) h'
        _ = B c := by rw [hχx]; exact hSderiv₀ _
    obtain ⟨c, rfl⟩ := hB.surjective v
    have push (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
        (hxs : x ∈ φ.source) (hφ₀ : φ x = 0) :
        (mfderiv I 𝓘(ℝ, V) φ x (J x c) : V) =
          J.chartPushforward φ.toOpenPartialHomeomorph 0 (mfderiv I 𝓘(ℝ, V) φ x c) := by
      have hh := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism φ.toOpenPartialHomeomorph hxs
        (φ.mdifferentiableAt (by simp) hxs)
        (φ.symm.mdifferentiableAt (by simp) (φ.map_source hxs))
      simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
        SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
        PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, hφ₀] at hh
      exact congrArg (fun L : E →L[ℝ] V ↦ L c) hh
    let Cψ := J.chartPushforward ψ.toOpenPartialHomeomorph 0
    let Cχ := J.chartPushforward χ.toOpenPartialHomeomorph 0
    let Dψ : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) ψ x
    have h₁ : Cψ (B c) = Cψ (Dψ c) :=
      congrArg (fun v : V ↦ Cψ v) (key c).symm
    have h₂ : Cψ (Dψ c) = Dψ (J x c) := (push ψ hxψ hψ₀).symm
    have h₃ : Dψ (J x c) = B (J x c) := key _
    have h₄ : B (J x c) = Cχ (B c) := push χ hxχ hχx
    have h₅ : Cχ (B c) = boundaryStandardComplex n (B c) :=
      congrArg (fun L : V →L[ℝ] V ↦ L (B c)) hχJ
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

end JainFirst
