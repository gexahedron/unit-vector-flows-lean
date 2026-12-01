module

public import JainFirst.Unconditional.ProductModel.CollarProfile
public import TauCeti.Geometry.Manifold.VectorBundle.Translate
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import TauCeti.Topology.IsLocalHomeomorph
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Chords of a small collar Hamiltonian (node `local-product-data`, step 1c)

Manuscript §4.2, proof of Lemma 4.3: *the small Morse Hamiltonian with one constant chord for each
critical point ... in a Weinstein neighbourhood*; §4.3, Lemma `lem:edge`. In the Weinstein chart
`W`, the Hamiltonian `ε H₁` is `ε f ∘ π` on the inner collar set, whose Hamiltonian vector field
for the canonical form is the vertical field `(0, -ε df)` (`hamiltonianVectorField_weinstein_eq`):
its trajectories are `t ↦ (q, p - t ε df_q)` (`hasMFDerivAt_weinsteinCurve`). Hence, for small
`ε`, a Hamiltonian chord from the brane to itself is constant at a critical point of `f`
(`exists_chord_eq_const`): it agrees, by uniqueness of integral curves
(`isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless`), with a model trajectory through one of
its interior points, chosen in a tube around the zero section (`generalized_tube_lemma`), and its
two endpoints on the zero section force `ε df_q = 0`.
-/

@[expose] public noncomputable section

open Set Filter TauCeti Bundle
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ProductModel

open JainFirst.Floer JainFirst

set_option autoImplicit false

variable {E : Type} [Fintype E]
  {F Hm P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Hm] {Im : ModelWithCorners ℝ F Hm} [Im.Boundaryless]
  [TopologicalSpace P] [ChartedSpace Hm P] [IsManifold Im ∞ P] {emb : P → Dart E → UnitSphere}
  {W : WeinsteinChart Im emb} {C : WeinsteinCollar W} {f : P → ℝ} {H₁ : (Dart E → UnitSphere) → ℝ}

omit [FiniteDimensional ℝ F] [Im.Boundaryless] in
/-- The differential of a function on `P`, as a covector in the model fibre `F →L[ℝ] ℝ` of the
cotangent bundle (the tangent space at `q` is the model space `F`). -/
def modelDifferential (f : P → ℝ) (q : P) : F →L[ℝ] ℝ :=
  mvfderiv Im f q

omit [FiniteDimensional ℝ F] [Im.Boundaryless] in
/-- The vertical tangent vector `(0, c)` at a covector `z`, in the preferred chart at `z`. -/
def verticalVector (z : CotangentBundle Im P) (c : F →L[ℝ] ℝ) :
    TangentSpace (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) z :=
  ((0 : F), c)

omit [FiniteDimensional ℝ F] in
/-- The canonical pairing with a vertical vector. -/
theorem cotangentPairing_vertical (c : F →L[ℝ] ℝ) (w : F × (F →L[ℝ] ℝ)) :
    cotangentPairing ((0 : F), c) w = -c w.1 := by
  simp [cotangentPairing]

/-- **The Hamiltonian vector field in the Weinstein chart.** On the inner collar set, where
`H₁ ∘ W = f ∘ π`, the Hamiltonian vector field of `H₁` is the image under the chart of the
vertical vector `(0, -df)`: in the cotangent model `ω((0, -df), w) = df(dπ w) = d(f ∘ π)(w)`. -/
theorem hamiltonianVectorField_weinstein_eq (hf : ContMDiff Im 𝓘(ℝ) ∞ f)
    (hH : IsCollarProfile C f H₁)
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    {z : CotangentBundle Im P} (hz : z ∈ C.inner) :
    (sphereProductForm (Dart E)).hamiltonianVectorField H₁ (W.map z) =
      mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z
        (verticalVector z (-modelDifferential (Im := Im) f z.proj)) := by
  have hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hzd : z ∈ W.domain := C.closure_outer_subset (subset_closure
    (C.closure_inner_subset (subset_closure hz)))
  have hloc := W.isLocalDiffeomorphOn hdim ⟨z, hzd⟩
  have hWd : MDifferentiableAt (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z :=
    hloc.mdifferentiableAt (by simp)
  have hsurj : Function.Surjective
      (mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z) :=
    (hloc.isInvertible_mfderiv (by simp)).surjective
  have hH₁d : MDifferentiableAt (sphereProductModel (Dart E)) 𝓘(ℝ) H₁ (W.map z) :=
    (hH.1 (W.map z)).mdifferentiableAt (by simp)
  -- `H₁ ∘ W = f ∘ π` near `z`.
  have hev : H₁ ∘ W.map =ᶠ[𝓝 z] f ∘ TotalSpace.proj := by
    filter_upwards [C.isOpen_inner.mem_nhds hz] with z' hz'
    simp only [Function.comp_apply, hH.2.2 z' hz']
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft] at hσ
  have key : ∀ u, (sphereProductForm (Dart E)).eval₂ (W.map z)
      ((sphereProductForm (Dart E)).hamiltonianVectorField H₁ (W.map z) -
        mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z
          (verticalVector z (-modelDifferential (Im := Im) f z.proj))) u = 0 := by
    intro u
    obtain ⟨w, rfl⟩ := hsurj u
    have hs : (sphereProductForm (Dart E)).eval₂ (W.map z)
        (mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z
          (verticalVector z (-modelDifferential (Im := Im) f z.proj)))
        (mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z w) =
        cotangentPairing (verticalVector z (-modelDifferential (Im := Im) f z.proj)) w :=
      W.symplectic z hzd _ w
    rw [SmoothBundleForm.eval₂_sub_left,
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.eval₂_hamiltonianVectorField, hs]
    -- `dH₁(dW w) = d(f ∘ π)(w) = df(w.1)`.
    have h1 : HasMFDerivAt (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ) (H₁ ∘ W.map) z
        ((mfderiv (sphereProductModel (Dart E)) 𝓘(ℝ) H₁ (W.map z)).comp
          (mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z)) :=
      hH₁d.hasMFDerivAt.comp z hWd.hasMFDerivAt
    have hπ : HasMFDerivAt (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) Im
        (TotalSpace.proj : CotangentBundle Im P → P) z (ContinuousLinearMap.fst ℝ F (F →L[ℝ] ℝ)) := by
      have h := ((Bundle.contMDiff_proj (IB := Im) (n := ∞) (fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ)) z
        |>.mdifferentiableAt (by simp)).hasMFDerivAt
      rwa [Bundle.mfderiv_proj] at h
    have h2 : HasMFDerivAt (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ) (f ∘ TotalSpace.proj) z
        ((mfderiv Im 𝓘(ℝ) f z.proj).comp (ContinuousLinearMap.fst ℝ F (F →L[ℝ] ℝ))) :=
      ((hf z.proj).mdifferentiableAt (by simp)).hasMFDerivAt.comp z hπ
    have h3 := h2.congr_of_eventuallyEq hev
    have hderiv := congrArg (fun L ↦ L w) (h1.mfderiv.symm.trans h3.mfderiv)
    have hcp : cotangentPairing (verticalVector z (-modelDifferential (Im := Im) f z.proj)) w =
        modelDifferential (Im := Im) f z.proj (Prod.fst w) :=
      (cotangentPairing_vertical _ w).trans (by rw [neg_apply, neg_neg])
    rw [hcp]
    exact sub_eq_zero.2 hderiv
  exact sub_eq_zero.1 (hσ (W.map z) _ key)

/-- **The model trajectories.** Inside the inner collar set, the curve
`t ↦ W ⟨q, p - (t - s) ε df_q⟩` is an integral curve of the Hamiltonian vector field of `ε H₁`. -/
theorem hasMFDerivAt_weinsteinCurve (hf : ContMDiff Im 𝓘(ℝ) ∞ f)
    (hH : IsCollarProfile C f H₁)
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (ε s : ℝ) (q : P) (p : F →L[ℝ] ℝ) (t : ℝ)
    (ht : (⟨q, p + (-(t - s) * ε) • modelDifferential (Im := Im) f q⟩ : CotangentBundle Im P) ∈
      C.inner) :
    HasMFDerivAt 𝓘(ℝ) (sphereProductModel (Dart E))
      (fun t ↦ W.map ⟨q, p + (-(t - s) * ε) • modelDifferential (Im := Im) f q⟩) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((sphereProductForm (Dart E)).hamiltonianVectorField
        (fun y ↦ ε * H₁ y)
        (W.map ⟨q, p + (-(t - s) * ε) • modelDifferential (Im := Im) f q⟩))) := by
  set df := modelDifferential (Im := Im) f q
  set z : CotangentBundle Im P := ⟨q, p + (-(t - s) * ε) • df⟩
  have hzd : z ∈ W.domain := C.closure_outer_subset (subset_closure
    (C.closure_inner_subset (subset_closure ht)))
  have hWd : MDifferentiableAt (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z :=
    (W.isLocalDiffeomorphOn hdim ⟨z, hzd⟩).mdifferentiableAt (by simp)
  have hc : HasDerivAt (fun t : ℝ ↦ p + (-(t - s) * ε) • df) (-(ε • df)) t := by
    have h := ((((hasDerivAt_id t).sub_const s).neg).mul_const ε).smul_const df
    simpa using h.const_add p
  have h1 := CotangentBundle.hasMFDerivAt_mk (I := Im) q hc.hasFDerivAt.hasMFDerivAt
  have h2 := hWd.hasMFDerivAt.comp t h1
  have hX : (sphereProductForm (Dart E)).hamiltonianVectorField (fun y ↦ ε * H₁ y) (W.map z) =
      ε • (sphereProductForm (Dart E)).hamiltonianVectorField H₁ (W.map z) := by
    rw [show (fun y ↦ ε * H₁ y) = ε • H₁ from rfl, SmoothTwoForm.hamiltonianVectorField_const_smul]
  have hv (r : ℝ) : verticalVector z (r • -(ε • df)) = (r * ε) • verticalVector z (-df) := by
    change ((0 : F), r • -(ε • df)) = (r * ε) • ((0 : F), -df)
    ext <;> simp [smul_smul]
  refine h2.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
  obtain ⟨r', rfl⟩ : ∃ r' : ℝ, r' = r := ⟨r, rfl⟩
  change mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z
      (verticalVector z (r' • -(ε • df))) =
    r' • (sphereProductForm (Dart E)).hamiltonianVectorField (fun y ↦ ε * H₁ y) (W.map z)
  rw [hv, map_smul, hX, hamiltonianVectorField_weinstein_eq hf hH hdim ht, smul_smul]

omit [FiniteDimensional ℝ F] [Im.Boundaryless] in
/-- The fibre translation by `u df`. -/
def fibreShift (f : P → ℝ) (u : ℝ) (z : CotangentBundle Im P) : CotangentBundle Im P :=
  ⟨z.proj, @HAdd.hAdd (F →L[ℝ] ℝ) (F →L[ℝ] ℝ) (F →L[ℝ] ℝ) _ z.2
    (u • modelDifferential (Im := Im) f z.proj)⟩

omit [FiniteDimensional ℝ F] [Im.Boundaryless] in
/-- The fibre translations by multiples of `df` depend continuously on the multiple and the
covector. -/
theorem continuous_fibreShift (hf : ContMDiff Im 𝓘(ℝ) ∞ f) :
    Continuous fun p : ℝ × CotangentBundle Im P ↦ fibreShift (Im := Im) f p.1 p.2 := by
  have hdf := (hf.of_le (m := (0 : WithTop ℕ∞) + 1) (by simp)).contMDiff_totalSpaceMk_mvfderiv
  have hg : ContMDiff (𝓘(ℝ).prod (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ))) (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 0
      (fun p : ℝ × CotangentBundle Im P ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ) p.2.proj (mvfderiv Im f p.2.proj)) :=
    hdf.comp ((Bundle.contMDiff_proj _).comp contMDiff_snd)
  have ht := ContMDiff.smul_totalSpace (a := fun p : ℝ × CotangentBundle Im P ↦ p.1)
    (contMDiff_fst (n := 0)) hg
  have hs : ContMDiff (𝓘(ℝ).prod (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ))) (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 0
      (fun p : ℝ × CotangentBundle Im P ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ) p.2.proj p.2.2) :=
    contMDiff_snd
  exact (hs.add_sectionAlong ht).continuous

/-- **Classification of the chords of a small multiple of a collar profile.** There is `ε₀ > 0`
such that for `0 < ε ≤ ε₀`, every chord from the brane to itself of a strip datum with
Hamiltonian `ε H₁` is constant, at the image of a critical point of `f`. The chord is compared,
by uniqueness of integral curves, with the model trajectory `t ↦ W ⟨q, p - (t - s) ε df_q⟩`
through one of its interior points, which stays in the inner collar set (tube lemma); its two
endpoints lie on the zero section, which forces `df_q = 0`. -/
theorem exists_chord_eq_const [CompactSpace P] [T2Space P] (hf : ContMDiff Im 𝓘(ℝ) ∞ f)
    (hH : IsCollarProfile C f H₁)
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2))) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ A : StripData (sphereProductForm (Dart E)),
      (∀ t x, A.hamiltonian (t, x) = ε * H₁ x) →
      ∀ x : HamiltonianChord A (range emb) (range emb),
        ∃ q, modelDifferential (Im := Im) f q = 0 ∧ ∀ t, x.val t = emb q := by
  -- The tube: translations by `u df` with `|u| < δ` keep a neighbourhood `N` of the zero
  -- section inside the inner collar set.
  have hΘ := continuous_fibreShift (Im := Im) hf
  have hZ : IsCompact (range fun q : P ↦ (⟨q, 0⟩ : CotangentBundle Im P)) :=
    isCompact_range (Bundle.contMDiff_zeroSection ℝ
      (fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ) (IB := Im) (n := ∞)).continuous
  have hsub : ({0} : Set ℝ) ×ˢ (range fun q : P ↦ (⟨q, 0⟩ : CotangentBundle Im P)) ⊆
      (fun p : ℝ × CotangentBundle Im P ↦ fibreShift (Im := Im) f p.1 p.2) ⁻¹' C.inner := by
    rintro ⟨u, z⟩ ⟨hu, q, rfl⟩
    rw [mem_singleton_iff] at hu
    subst hu
    simp only [mem_preimage, fibreShift, zero_smul]
    convert C.zero_mem q using 1
    exact congrArg (TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ) q)
      (add_zero (0 : F →L[ℝ] ℝ))
  obtain ⟨U, N, hU, hN, h0U, hZN, hUN⟩ :=
    generalized_tube_lemma isCompact_singleton hZ (C.isOpen_inner.preimage hΘ) hsub
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
  refine ⟨δ / 2, half_pos hδ, fun ε hε hεδ A hA x ↦ ?_⟩
  have hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  -- The autonomous Hamiltonian vector field `v` of `ε H₁`.
  set v := (sphereProductForm (Dart E)).hamiltonianVectorField (fun y ↦ ε * H₁ y) with hv_def
  have hvC : ContMDiff (sphereProductModel (Dart E)) (sphereProductModel (Dart E)).tangent 1
      (fun y ↦ (⟨y, v y⟩ : TangentBundle (sphereProductModel (Dart E)) (Dart E → UnitSphere))) :=
    hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp)
      ((contMDiff_const.mul hH.1).of_le (by simp))
  -- The chord as a curve on `ℝ`.
  set γ : ℝ → Dart E → UnitSphere := x.val ∘ chordParameter with hγ_def
  have hγc : Continuous γ := x.val.continuous.comp continuous_projIcc
  have hγ : IsMIntegralCurveOn γ v (Ioo 0 1) := by
    intro t ht
    have hd : MDifferentiableAt 𝓘(ℝ) (sphereProductModel (Dart E)) γ t :=
      (x.property.2.2.1.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp)
    have heq := x.property.2.2.2 t ht
    rw [show (fun y ↦ A.hamiltonian (t, y)) = fun y ↦ ε * H₁ y from funext (hA t)] at heq
    refine (hd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
    change _ = (1 : ℝ) • v (γ t)
    rw [one_smul]
    exact heq
  -- Its initial point is on the zero section.
  obtain ⟨q₀, hq₀⟩ := x.property.1
  have hγ0 : γ 0 = W.map ⟨q₀, 0⟩ := by
    rw [hγ_def, Function.comp_apply, show chordParameter 0 = chordStart from
      projIcc_left zero_le_one, ← hq₀, W.zero_section]
  -- Some interior point of the chord lies in `W (N ∩ domain)`.
  have hopen : IsOpen (W.map '' (N ∩ W.domain)) :=
    ((W.isLocalDiffeomorphOn hdim).isLocalHomeomorphOn.mono inter_subset_right).isOpen_image
      (hN.inter W.isOpen_domain)
  have hmem0 : γ 0 ∈ W.map '' (N ∩ W.domain) :=
    ⟨⟨q₀, 0⟩, ⟨hZN ⟨q₀, rfl⟩, W.zero_mem q₀⟩, hγ0.symm⟩
  obtain ⟨s, hsN, hsI⟩ := (((hγc.continuousAt.eventually (hopen.mem_nhds hmem0)).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨⟨qs, ps₀⟩, ⟨hzsN, hzsd⟩, hzs⟩ := hsN
  set ps : F →L[ℝ] ℝ := ps₀ with hps_def
  -- The model trajectory through `γ s`.
  set γ' : ℝ → Dart E → UnitSphere := fun t ↦
    W.map ⟨qs, ps + (-(t - s) * ε) • modelDifferential (Im := Im) f qs⟩ with hγ'_def
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (⟨qs, ps + (-(t - s) * ε) • modelDifferential (Im := Im) f qs⟩ :
        CotangentBundle Im P) ∈ C.inner := by
    have hts : |t - s| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [ht.2, hsI.1], by linarith [ht.1, hsI.2]⟩
    have hu : -(t - s) * ε ∈ U := hδU (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_neg, abs_of_pos hε]
      nlinarith [abs_nonneg (t - s)])
    exact hUN (show (-(t - s) * ε, (⟨qs, ps₀⟩ : CotangentBundle Im P)) ∈ U ×ˢ N from
      ⟨hu, hzsN⟩)
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (⟨qs, ps + (-(t - s) * ε) • modelDifferential (Im := Im) f qs⟩ :
        CotangentBundle Im P) ∈ W.domain :=
    C.closure_outer_subset (subset_closure (C.closure_inner_subset (subset_closure (hin t ht))))
  have hγ' : IsMIntegralCurveOn γ' v (Ioo 0 1) := fun t ht ↦
    (hasMFDerivAt_weinsteinCurve hf hH hdim ε s qs ps t
      (hin t (Ioo_subset_Icc_self ht))).hasMFDerivWithinAt
  have hss : γ s = γ' s := by
    rw [← hzs, hγ'_def]
    simp only [sub_self, neg_zero, zero_mul, zero_smul]
    exact congrArg (fun c : F →L[ℝ] ℝ ↦ W.map ⟨qs, c⟩) (add_zero ps).symm
  have hEqI := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hsI hvC hγ hγ' hss
  have hγ'c : ContinuousOn γ' (Icc 0 1) := fun t ht ↦
    (hasMFDerivAt_weinsteinCurve hf hH hdim ε s qs ps t (hin t ht)).continuousAt.continuousWithinAt
  have hEq : EqOn γ γ' (Icc 0 1) := hEqI.of_subset_closure hγc.continuousOn hγ'c
    Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  -- At `t = 0`: the trajectory starts on the zero section.
  have h0 := W.injOn (W.zero_mem q₀) (hdom 0 ⟨le_rfl, zero_le_one⟩)
    (hγ0.symm.trans (hEq ⟨le_rfl, zero_le_one⟩))
  obtain ⟨rfl, h0'⟩ := TotalSpace.mk.inj h0
  have hps : ps + (-(0 - s) * ε) • modelDifferential (Im := Im) f q₀ = 0 := (eq_of_heq h0').symm
  -- At `t = 1`: it ends on the zero section.
  obtain ⟨q₁, hq₁⟩ := x.property.2.1
  have hγ1 : γ 1 = W.map ⟨q₁, 0⟩ := by
    rw [hγ_def, Function.comp_apply, show chordParameter 1 = chordFinish from
      projIcc_right zero_le_one, ← hq₁, W.zero_section]
  have h1 := W.injOn (W.zero_mem q₁) (hdom 1 ⟨zero_le_one, le_rfl⟩)
    (hγ1.symm.trans (hEq ⟨zero_le_one, le_rfl⟩))
  obtain ⟨rfl, h1'⟩ := TotalSpace.mk.inj h1
  have hps1 : ps + (-(1 - s) * ε) • modelDifferential (Im := Im) f q₁ = 0 := (eq_of_heq h1').symm
  -- Hence `ε df = 0`.
  have hdf : modelDifferential (Im := Im) f q₁ = 0 := by
    have h := sub_eq_zero.2 (hps1.trans hps.symm)
    have h2 : (-ε) • modelDifferential (Im := Im) f q₁ = 0 := by
      rw [← h]
      module
    exact (smul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 hε.ne')
  have hps0 : ps = 0 := by simpa [hdf] using hps
  refine ⟨q₁, hdf, fun t ↦ ?_⟩
  have ht := hEq t.2
  rw [hγ_def, hγ'_def] at ht
  simp only [Function.comp_apply, projIcc_val, hdf, smul_zero, add_zero, hps0] at ht
  exact ht.trans (W.zero_section q₁)

end JainFirst.Unconditional.ProductModel
