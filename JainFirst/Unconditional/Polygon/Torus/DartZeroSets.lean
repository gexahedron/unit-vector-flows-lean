module

public import JainFirst.Unconditional.Polygon.Torus.FrameInputReduction
public import JainFirst.Floer.V4.Cards.PotentialGeometry
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightC1
public import JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.PotentialGeometry

/-!
# Zero sets of the dart derivatives of a height-pair strip (gate2-torus3, package G7)

`torusDartZeroSets G φ X Y : TorusDartZeroSets G φ X Y`: for every strip `u` of the height pair
`pair₀ X Y` (any labels) and every dart `d`, either `∂ₛ` of the `d`-th ambient factor of the
literal map `stripAmbient u.map` vanishes on the whole open strip, or its zero set in the open
strip is Lebesgue null.

Proof. Let `v` be the straightened map (`chordFlowStraightenedMap`), `u_t = φ_t v_t` with `φ_t` the
literal Hamiltonian time map, which is the product of the height rotations
(`chordFlow_eq_productRotation_of_height`). Hence the ambient `s`-derivative of `u_d` is the
rotation of the ambient `s`-derivative of `v_d` (`fderiv_stripAmbient_s_eq_rotation`), and it
vanishes iff the manifold derivative `(∂ₛv)_d` does. The straightened map solves
`∂ₜv = J₀ ∂ₛv` (`chordFlowStraightenedMap_equation`, `roundGraphHeightPairData_pulledStructure`),
so `w ↦ v(re w, im w)` is `J₀`-holomorphic and its `d`-th Riemann-sphere coordinate
`g_d = roundRiemannSphere.symm ∘ v_d` is holomorphic (`mdifferentiableAt_sphereCoordinate`).
In a chart of `OnePoint ℂ` the map `g_d` is analytic and the real derivative of the chart
expression in the direction `1` is the complex derivative; since chart and coordinates are local
diffeomorphisms it vanishes iff `(∂ₛv)_d` does. The identity theorem for the analytic derivative
gives a local dichotomy (locally all zero, or punctured-locally nonzero); connectedness of the
open strip and second countability give the global dichotomy (`subset_or_countable_of_local_dichotomy`),
and countable sets are null.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

/-! ### A global dichotomy from a local one -/

/-- If every point of a preconnected set `Ω ⊆ ℂ` has a neighbourhood inside `Z ⊆ Ω` or a
punctured neighbourhood avoiding `Z`, then `Z` is all of `Ω` or countable. -/
theorem subset_or_countable_of_local_dichotomy {Ω Z : Set ℂ} (hΩ : IsPreconnected Ω)
    (hZ : Z ⊆ Ω)
    (hloc : ∀ w ∈ Ω, (∀ᶠ w' in 𝓝 w, w' ∈ Z) ∨ ∀ᶠ w' in 𝓝[≠] w, w' ∉ Z) :
    Ω ⊆ Z ∨ Z.Countable := by
  by_cases h : (Ω ∩ interior Z).Nonempty
  · left
    refine (hΩ.subset_of_closure_inter_subset isOpen_interior h ?_).trans interior_subset
    rintro x ⟨hx, hxΩ⟩
    rcases hloc x hxΩ with h1 | h2
    · exact mem_interior_iff_mem_nhds.2 h1
    · rw [eventually_nhdsWithin_iff] at h2
      obtain ⟨w, hw, hwi⟩ := mem_closure_iff_nhds.1 hx _ h2
      by_cases hwx : w = x
      · exact hwx ▸ hwi
      · exact absurd (interior_subset hwi) (hw hwx)
  · right
    have hdisc : IsDiscrete Z := by
      rw [isDiscrete_iff_nhdsNE]
      intro x hx
      rcases hloc x (hZ hx) with h1 | h2
      · exact absurd ⟨x, hZ hx, mem_interior_iff_mem_nhds.2 h1⟩ h
      · exact inf_principal_eq_bot.2 h2
    exact (HereditarilyLindelofSpace.isHereditarilyLindelof_univ.isLindelof_subset
      (subset_univ Z)).countable_of_isDiscrete hdisc

/-! ### Riemann-sphere coordinates of a holomorphic strip -/

/-- The real coordinates of a complex number. -/
@[expose] def complexPoint (w : ℂ) : Point := (w.re, w.im)

theorem hasFDerivAt_complexPoint (w : ℂ) :
    HasFDerivAt complexPoint (Complex.equivRealProdCLM : ℂ →L[ℝ] Point) w :=
  Complex.equivRealProdCLM.hasFDerivAt

private theorem pi_self_model' (𝕜 F ι : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] :
    ModelWithCorners.pi (fun _ : ι ↦ 𝓘(𝕜, F)) = 𝓘(𝕜, ι → F) := by
  ext1 <;> simp [ModelWithCorners.pi]

variable {D : Type} [Fintype D]

local notation "Iₛ" => sphereProductModel D
local notation "P" => (D → UnitSphere)
local notation "J₀" => potentialProductStructure D

/-- **Holomorphic sphere coordinates.** If `v` satisfies `∂ₜv = J₀ ∂ₛv` at `complexPoint w`, then the
`d`-th Riemann-sphere coordinate of `w ↦ v(re w, im w)` is complex differentiable at `w`. -/
theorem mdifferentiableAt_sphereCoordinate {v : Point → P} {w : ℂ}
    (hv : MDifferentiableAt 𝓘(ℝ, Point) Iₛ v (complexPoint w))
    (heq : mfderiv 𝓘(ℝ, Point) Iₛ v (complexPoint w) (0, 1) =
      (J₀).toEndomorphism (v (complexPoint w)) (mfderiv 𝓘(ℝ, Point) Iₛ v (complexPoint w) (1, 0)))
    (d : D) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun w' ↦ potentialSphereCoordinates D (v (complexPoint w')) d) w := by
  have hγ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Point) complexPoint w
      (Complex.equivRealProdCLM : ℂ →L[ℝ] Point) :=
    (hasFDerivAt_complexPoint w).hasMFDerivAt
  have hf := hv.hasMFDerivAt.comp w hγ
  have hmf : mfderiv 𝓘(ℝ, ℂ) Iₛ (v ∘ complexPoint) w =
      (mfderiv 𝓘(ℝ, Point) Iₛ v (complexPoint w)).comp
        (Complex.equivRealProdCLM : ℂ →L[ℝ] Point) := hf.mfderiv
  have hps : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J₀
      (v ∘ complexPoint) w := by
    refine isPseudoholomorphicAt_iff_mfderiv.mpr ⟨hf.mdifferentiableAt, fun b ↦ ?_⟩
    have hI : (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) w b =
        Complex.I * (show ℂ from b) := by
      simpa only [smul_eq_mul] using
        (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) w b)
    refine (congrArg (mfderiv 𝓘(ℝ, ℂ) Iₛ (v ∘ complexPoint) w) hI).trans ?_
    rw [mul_comm Complex.I (show ℂ from b)]
    have hL : (mfderiv 𝓘(ℝ, ℂ) Iₛ (v ∘ complexPoint) w) Complex.I =
        (J₀).toEndomorphism ((v ∘ complexPoint) w)
          ((mfderiv 𝓘(ℝ, ℂ) Iₛ (v ∘ complexPoint) w) (1 : ℂ)) := by
      rw [hmf]
      exact heq
    exact (mfderiv 𝓘(ℝ, ℂ) Iₛ (v ∘ complexPoint) w).toLinearMap.apply_mul_I_eq_of_apply_I_eq
      (A := ((J₀).toEndomorphism ((v ∘ complexPoint) w)).toLinearMap) hL
      ((J₀).apply_apply ((v ∘ complexPoint) w)) b
  have hc : IsPseudoholomorphicAt J₀
      (SmoothAlmostComplexStructure.ofComplexManifold (D → ℂ) (D → OnePoint ℂ))
      (potentialSphereCoordinates D) ((v ∘ complexPoint) w) :=
    isPseudoholomorphicAt_iff_mfderiv.2
      ⟨(potentialSphereCoordinates D).mdifferentiable (by simp) _,
        SmoothAlmostComplexStructure.mfderiv_pullback_apply (potentialSphereCoordinates D)
          (SmoothAlmostComplexStructure.ofComplexManifold (D → ℂ) (D → OnePoint ℂ)) _⟩
  have hd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, D → ℂ) (potentialSphereCoordinates D ∘ v ∘ complexPoint)
      w := isPseudoholomorphicAt_ofComplexManifold_iff.mp (hc.comp hps)
  have hi : MDifferentiableAt 𝓘(ℂ, D → ℂ) 𝓘(ℂ, ℂ)
      (fun p : D → OnePoint ℂ ↦ p d) (potentialSphereCoordinates D (v (complexPoint w))) := by
    rw [← pi_self_model' ℂ ℂ D]
    exact mdifferentiableAt_apply
  exact MDifferentiableAt.comp (g := fun p : D → OnePoint ℂ ↦ p d) w hi hd

/-- The `d`-th Riemann-sphere coordinate is the inverse round stereographic map of the `d`-th
factor. -/
theorem potentialSphereCoordinates_apply_eq (p : P) (d : D) :
    potentialSphereCoordinates D p d = roundRiemannSphere.symm (p d) := by
  rw [potentialSphereCoordinates_apply, roundRiemannSphere_symm_apply]

/-- **Real chain rule in a chart.** The real derivative in the direction `1` of the chart
expression of the `d`-th sphere coordinate of `w ↦ v(re w, im w)` vanishes iff the `d`-th component
of `∂ₛv` does. -/
theorem fderiv_chart_sphereCoordinate_eq_zero_iff {v : Point → P} {w : ℂ}
    (hv : MDifferentiableAt 𝓘(ℝ, Point) Iₛ v (complexPoint w)) (d : D) (x₀ : OnePoint ℂ)
    (hsrc : roundRiemannSphere.symm (v (complexPoint w) d) ∈ (chartAt ℂ x₀).source) :
    fderiv ℝ (fun w' ↦ chartAt ℂ x₀ (roundRiemannSphere.symm (v (complexPoint w') d))) w 1 = 0 ↔
      (mfderiv 𝓘(ℝ, Point) Iₛ v (complexPoint w) (1, 0)) d = 0 := by
  set p := v (complexPoint w) with hp
  have hγ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Point) complexPoint w
      (Complex.equivRealProdCLM : ℂ →L[ℝ] Point) :=
    (hasFDerivAt_complexPoint w).hasMFDerivAt
  have hv' := hv.hasMFDerivAt.comp w hγ
  have hpr := (TauCeti.hasMFDerivAt_apply (I := fun _ : D ↦ 𝓡 2) d p).comp w hv'
  have hc : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) roundRiemannSphere.symm (p d)
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) roundRiemannSphere.symm (p d)) :=
    (roundRiemannSphere.symm.mdifferentiable (by simp) (p d)).hasMFDerivAt
  have hsrc' : roundRiemannSphere.symm (p d) ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source := by
    rwa [extChartAt_source]
  have hκ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀) (roundRiemannSphere.symm (p d))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀) (roundRiemannSphere.symm (p d))) :=
    (mdifferentiableAt_extChartAt hsrc).hasMFDerivAt
  have hall := hκ.comp w (hc.comp w hpr)
  have hfun : (extChartAt 𝓘(ℝ, ℂ) x₀ ∘ roundRiemannSphere.symm ∘
      (fun q : P ↦ q d) ∘ v ∘ complexPoint) =
      fun w' ↦ chartAt ℂ x₀ (roundRiemannSphere.symm (v (complexPoint w') d)) := by
    funext w'
    simp only [comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id_eq]
  rw [hfun] at hall
  rw [hall.hasFDerivAt.fderiv]
  have h1 : (Complex.equivRealProdCLM : ℂ →L[ℝ] Point) 1 = (1, 0) := by
    ext <;> simp
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀) (roundRiemannSphere.symm (p d)))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) roundRiemannSphere.symm (p d))
        ((mfderiv 𝓘(ℝ, Point) Iₛ v (complexPoint w)
          ((Complex.equivRealProdCLM : ℂ →L[ℝ] Point) 1)) d)) = 0 ↔ _
  rw [h1]
  have hiκ := (isInvertible_mfderiv_extChartAt hsrc').injective
  have hic := (roundRiemannSphere.symm.isInvertible_mfderiv (by simp) (x := p d)).injective
  constructor
  · intro h
    apply hic
    apply hiκ
    rw [h, map_zero, map_zero]
  · intro h
    rw [h, map_zero, map_zero]

/-- The complex derivative of a complex differentiable function is its real derivative in the
direction `1`. -/
theorem deriv_eq_fderiv_one {h : ℂ → ℂ} {w : ℂ} (hd : DifferentiableAt ℂ h w) :
    deriv h w = fderiv ℝ h w 1 := by
  rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
    fderiv_apply_one_eq_deriv]

/-! ### The straightened strip of a height pair -/

section Strip

/-- The nondegeneracy of the product sphere form. -/
theorem sphereNondeg (E : Type) [Fintype E] : (sphereProductForm (Dart E)).IsNondegenerate :=
  (sphereProductForm_isSymplectic (Dart E)).isNondegenerate

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Iₜ" => sphereProductModel (Dart E)
local notation "pair₀" => roundGraphHeightPairData G φ

variable {X Y : Option V2.Label}
  {input output : HamiltonianChord (roundGraphHeightPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (roundGraphHeightPairData G φ X Y) input output)

private theorem closedStrip_mem_nhds₉ {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

/-- The straightened strip solves `∂ₜv = J₀ ∂ₛv` on the open strip. -/
theorem straightened_equation {z : Point} (hz : z ∈ openStrip) :
    mfderiv 𝓘(ℝ, Point) Iₜ (stripMap (chordFlowStraightenedMap (sphereNondeg E) u)) z (0, 1) =
      (potentialProductStructure Dt).toEndomorphism
        (stripMap (chordFlowStraightenedMap (sphereNondeg E) u) z)
        (mfderiv 𝓘(ℝ, Point) Iₜ (stripMap (chordFlowStraightenedMap (sphereNondeg E) u)) z (1, 0)) := by
  have h := chordFlowStraightenedMap_equation (sphereNondeg E) u hz
  simp only at h
  rw [roundGraphHeightPairData_pulledStructure G φ X Y] at h
  have ha : mfderiv 𝓘(ℝ, Point) Iₜ (stripMap (chordFlowStraightenedMap (sphereNondeg E) u)) z (1, 0) =
      -(potentialProductStructure Dt).toEndomorphism
        (stripMap (chordFlowStraightenedMap (sphereNondeg E) u) z)
        (mfderiv 𝓘(ℝ, Point) Iₜ (stripMap (chordFlowStraightenedMap (sphereNondeg E) u)) z (0, 1)) :=
    eq_neg_of_add_eq_zero_left h
  rw [ha, map_neg]
  change _ = -(potentialProductStructure Dt (stripMap (chordFlowStraightenedMap (sphereNondeg E) u) z)
    (potentialProductStructure Dt (stripMap (chordFlowStraightenedMap (sphereNondeg E) u) z) _))
  rw [(potentialProductStructure Dt).apply_apply, neg_neg]

/-- The literal strip is the height rotation of the straightened strip. -/
theorem stripAmbient_eq_ambientRotation {q : Point} (hq : q ∈ closedStrip) :
    stripAmbient u.map q =
      ambientRotation (fun e ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y e) q.2)
        (stripAmbient (chordFlowStraightenedMap (sphereNondeg E) u) q) := by
  unfold stripAmbient
  rw [← sphereProductInclusion_productRotation, stripMap_chordFlowStraightenedMap (sphereNondeg E) u hq]
  congr 1
  have h := chordFlow_eq_productRotation_of_height (pair₀ X Y) (roundGraphHeightAxes G φ X Y)
    (roundGraphHeightPairData_vectorField G φ X Y) 0 q.2
  simp only [sub_zero] at h
  rw [← h, chordFlow_trans (pair₀ X Y) (sphereNondeg E), chordFlow_self]

omit [Fintype V] in
theorem differentiableAt_stripAmbient_of_smooth {map : C(ChordInterval × ChordInterval, Dt → UnitSphere)}
    (hsmooth : ContMDiffOn 𝓘(ℝ, Point) Iₜ ∞ (stripMap map) closedStrip) {z : Point}
    (hz : z ∈ openStrip) : DifferentiableAt ℝ (stripAmbient map) z := by
  have hum : MDifferentiableAt 𝓘(ℝ, Point) Iₜ (stripMap map) z :=
    ((hsmooth z (Ioo_subset_Icc_self hz)).contMDiffAt (closedStrip_mem_nhds₉ hz)).mdifferentiableAt
      (by simp)
  have hi : MDifferentiableAt Iₜ 𝓘(ℝ, Dt → Vec3) (sphereProductInclusion Dt) (stripMap map z) :=
    (sphereProductInclusion_contMDiff Dt).mdifferentiableAt (by simp)
  exact (hi.comp z hum).differentiableAt

/-- The `s`-derivative of the literal strip is the rotated `s`-derivative of the straightened
strip. -/
theorem fderiv_stripAmbient_s_eq_rotation {z : Point} (hz : z ∈ openStrip) :
    fderiv ℝ (stripAmbient u.map) z (1, 0) =
      ambientRotation (fun e ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y e) z.2)
        (fderiv ℝ (stripAmbient (chordFlowStraightenedMap (sphereNondeg E) u)) z (1, 0)) := by
  set L := ambientRotation (fun e ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y e) z.2)
  have hF := differentiableAt_stripAmbient_of_smooth u.smooth hz
  have hFv := differentiableAt_stripAmbient_of_smooth (chordFlowStraightenedMap_smooth (sphereNondeg E) u) hz
  have hℓ : HasDerivAt (fun s : ℝ ↦ ((s, z.2) : Point)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq z.1 hℓ rfl
  have h2 := (L.hasFDerivAt.comp z hFv.hasFDerivAt).comp_hasDerivAt_of_eq z.1 hℓ rfl
  have hfun : (stripAmbient u.map ∘ fun s : ℝ ↦ ((s, z.2) : Point)) =
      ((L ∘ stripAmbient (chordFlowStraightenedMap (sphereNondeg E) u)) ∘ fun s : ℝ ↦ ((s, z.2) : Point)) := by
    funext s
    exact stripAmbient_eq_ambientRotation G φ u (q := (s, z.2)) (Ioo_subset_Icc_self hz)
  rw [← hfun] at h2
  exact h1.unique h2

/-- The `d`-th component of `∂ₛ` of the literal strip vanishes iff that of the straightened strip
does. -/
theorem fderiv_stripAmbient_s_component_eq_zero_iff {z : Point} (hz : z ∈ openStrip) (d : Dt) :
    fderiv ℝ (stripAmbient u.map) z (1, 0) d = 0 ↔
      (mfderiv 𝓘(ℝ, Point) Iₜ (stripMap (chordFlowStraightenedMap (sphereNondeg E) u)) z (1, 0)) d = 0 := by
  rw [fderiv_stripAmbient_s_eq_rotation G φ u hz, ambientRotation_apply,
    map_eq_zero_iff _ (rotationIsometry _).injective,
    fderiv_stripAmbient (chordFlowStraightenedMap_smooth (sphereNondeg E) u) hz,
    sphereProductInclusion_mfderiv_apply]
  exact (injective_mvfderiv_subtypeVal_sphere (n := 2) _).eq_iff' (map_zero _)

theorem continuous_complexPoint : Continuous complexPoint :=
  Complex.equivRealProdCLM.continuous

/-- **Package G7: the zero sets of the dart derivatives.** For every strip of a height pair and
every dart, `∂ₛ` of the dart factor of the literal ambient map vanishes on the whole open strip,
or its zero set in the open strip is Lebesgue null. -/
theorem torusDartZeroSets (X Y : Option V2.Label) : TorusDartZeroSets G φ X Y := by
  intro input output u d
  set v := stripMap (chordFlowStraightenedMap (sphereNondeg E) u) with hv
  let Ω : Set ℂ := complexPoint ⁻¹' openStrip
  let Z : Set ℂ := {w | complexPoint w ∈ openStrip ∧
    fderiv ℝ (stripAmbient u.map) (complexPoint w) (1, 0) d = 0}
  have hΩ : IsPreconnected Ω := by
    have hc : Convex ℝ (Complex.imLm ⁻¹' Ioo (0 : ℝ) 1) :=
      (convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm
    exact hc.isPreconnected
  have hΩo : IsOpen Ω := (isOpen_Ioo.preimage continuous_snd).preimage continuous_complexPoint
  have hvd : ∀ w ∈ Ω, MDifferentiableAt 𝓘(ℝ, Point) Iₜ v (complexPoint w) := fun w hw ↦
    (((chordFlowStraightenedMap_smooth (sphereNondeg E) u) _ (Ioo_subset_Icc_self hw)).contMDiffAt
      (closedStrip_mem_nhds₉ hw)).mdifferentiableAt (by simp)
  have hhol : ∀ w ∈ Ω, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun w' ↦ roundRiemannSphere.symm (v (complexPoint w') d)) w := by
    intro w hw
    have h := mdifferentiableAt_sphereCoordinate (hvd w hw) (straightened_equation G φ u hw) d
    simpa only [potentialSphereCoordinates_apply_eq] using h
  have hloc : ∀ w₀ ∈ Ω, (∀ᶠ w in 𝓝 w₀, w ∈ Z) ∨ ∀ᶠ w in 𝓝[≠] w₀, w ∉ Z := by
    intro w₀ hw₀
    let g : ℂ → OnePoint ℂ := fun w' ↦ roundRiemannSphere.symm (v (complexPoint w') d)
    let x₀ : OnePoint ℂ := g w₀
    let κ := chartAt ℂ x₀
    have hn1 : ∀ᶠ w in 𝓝 w₀, w ∈ Ω := hΩo.mem_nhds hw₀
    have hn2 : ∀ᶠ w in 𝓝 w₀, g w ∈ κ.source := (hhol w₀ hw₀).continuousAt.preimage_mem_nhds
      (κ.open_source.mem_nhds (mem_chart_source ℂ x₀))
    have hnear : ∀ᶠ w in 𝓝 w₀, w ∈ Ω ∧ g w ∈ κ.source := hn1.and hn2
    have hdiff : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ (κ ∘ g) w := by
      filter_upwards [hnear] with w hw
      exact ((mdifferentiableAt_atlas (chart_mem_atlas ℂ x₀) hw.2).comp w
        (hhol w hw.1)).differentiableAt
    have hA : AnalyticAt ℂ (κ ∘ g) w₀ := Complex.analyticAt_iff_eventually_differentiableAt.2 hdiff
    have hiff : ∀ᶠ w in 𝓝 w₀, (w ∈ Z ↔ deriv (κ ∘ g) w = 0) := by
      filter_upwards [hnear, hdiff] with w hw hwd
      rw [deriv_eq_fderiv_one hwd]
      change (complexPoint w ∈ openStrip ∧ _) ↔ fderiv ℝ (fun w' ↦ chartAt ℂ x₀
        (roundRiemannSphere.symm (v (complexPoint w') d))) w 1 = 0
      rw [fderiv_chart_sphereCoordinate_eq_zero_iff (hvd w hw.1) d x₀ hw.2,
        ← fderiv_stripAmbient_s_component_eq_zero_iff G φ u hw.1 d]
      exact and_iff_right hw.1
    rcases hA.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · left
      filter_upwards [h, hiff] with w hw hw'
      exact hw'.2 hw
    · right
      filter_upwards [h, hiff.filter_mono nhdsWithin_le_nhds] with w hw hw'
      exact fun hz ↦ hw (hw'.1 hz)
  rcases subset_or_countable_of_local_dichotomy hΩ (Z := Z) (fun w (hw : w ∈ Z) ↦ hw.1) hloc with h | h
  · left
    intro z hz
    exact (h (show (⟨z.1, z.2⟩ : ℂ) ∈ Ω from hz)).2
  · right
    have hS : {z : Point | z ∈ openStrip ∧ fderiv ℝ (stripAmbient u.map) z (1, 0) d = 0} ⊆
        complexPoint '' Z := fun z hz ↦ ⟨⟨z.1, z.2⟩, hz, rfl⟩
    exact measure_mono_null hS ((h.image _).measure_zero volume)

end Strip

end JainFirst.Unconditional.Polygon.Torus
