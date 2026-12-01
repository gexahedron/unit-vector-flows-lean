module

public import JainFirst.Unconditional.Polygon.Caps.Excision.BoundaryDensity
public import JainFirst.DiscGaugedRiemannRoch
public import TauCeti.Topology.Circle.Loop

/-!
# Loops of totally real planes from local smooth bases (node `linear-excision`, package G)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9): the glued boundary condition
of the capped polygon is a loop of totally real planes on the boundary of the closed disc, and the
glued operator is the disc operator of McDuff–Salamon, *J-holomorphic curves*, 2nd ed.,
Theorem C.1.10, which needs the loop as a `TotallyRealLoop` (a continuous complex frame along the
interval) with a `C¹` (here smooth) projection field. Both are produced from LOCAL smooth real bases.

* `realSubspace r = ℝʳ ⊂ ℂʳ`, `realPartL r` the coordinatewise real part;
  `realSubspace_isMaximalTotallyReal`.
* `basisFrame b`: the complex-linear map `ε_j ↦ b_j`; `map_realSubspace_basisFrame`:
  it maps `ℝʳ` onto the real span of `b`; `isUnit_basisFrame`: for a real basis `b` of a maximal
  totally real plane it is invertible; `projection_eq_basisFrame`: the projection onto the plane
  along its `I`-image is `B ∘ re ∘ B⁻¹`; `contDiffOn_basisProjection`: smooth dependence.
* `HasLocalSmoothBases Λ`: every circle point has a neighbourhood in `ℂ` carrying a smooth real
  basis of `Λ`. `HasLocalSmoothBases.isSmoothTotallyRealBoundary`, `exists_interval_frame`
  (continuous complex frame along `[0, 1]`, by Lebesgue-number gluing
  `A'(t) = B(t) B(T)⁻¹ A(T)`), `circleLoop` with `circlePlanes_circleLoop`.
-/

public noncomputable section

open Complex Filter Metric Set TauCeti JainFirst.DiscSobolev
open scoped ContDiff Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps.Excision

variable {r : ℕ}

/-- The imaginary unit as a real endomorphism of `ℂʳ`. -/
abbrev imagUnit (r : ℕ) : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ) :=
  (LinearMap.lsmul ℂ (Fin r → ℂ) I).restrictScalars ℝ

/-! ### The standard real subspace -/

/-- The standard real subspace `ℝʳ ⊂ ℂʳ`. -/
@[expose] def realSubspace (r : ℕ) : Submodule ℝ (Fin r → ℂ) where
  carrier := {x | ∀ j, (x j).im = 0}
  add_mem' := fun ha hb j ↦ by simp [ha j, hb j]
  zero_mem' := fun j ↦ by simp
  smul_mem' := fun c x hx j ↦ by simp [hx j]

theorem mem_realSubspace {x : Fin r → ℂ} : x ∈ realSubspace r ↔ ∀ j, (x j).im = 0 := Iff.rfl

/-- The coordinatewise real part, as a real projection of `ℂʳ` onto `ℝʳ`. -/
@[expose] def realPartL (r : ℕ) : (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) :=
  ContinuousLinearMap.pi fun j ↦
    Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.proj j))

theorem realPartL_apply (x : Fin r → ℂ) (j : Fin r) : realPartL r x j = ((x j).re : ℂ) := rfl

theorem realPartL_of_mem {x : Fin r → ℂ} (hx : x ∈ realSubspace r) : realPartL r x = x := by
  funext j
  rw [realPartL_apply]
  apply Complex.ext <;> simp [hx j]

theorem realPartL_I_smul_of_mem {x : Fin r → ℂ} (hx : x ∈ realSubspace r) :
    realPartL r (I • x) = 0 := by
  funext j
  rw [realPartL_apply]
  simp [hx j]

/-- `ℝʳ` is maximal totally real in `ℂʳ`. -/
theorem realSubspace_isMaximalTotallyReal :
    IsMaximalTotallyReal (imagUnit r) (realSubspace r) := by
  rw [isMaximalTotallyReal_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx'
    funext j
    have h1 := hx j
    have h2 := hy j
    change (I • y) j = 0
    simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
    apply Complex.ext <;> simp_all
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let u : Fin r → ℂ := fun j ↦ ((x j).re : ℂ)
    let v : Fin r → ℂ := fun j ↦ ((x j).im : ℂ)
    have hu : u ∈ realSubspace r := fun j ↦ by simp [u]
    have hv : v ∈ realSubspace r := fun j ↦ by simp [v]
    refine Submodule.mem_sup.2 ⟨u, hu, I • v, Submodule.mem_map.2 ⟨v, hv, rfl⟩, ?_⟩
    funext j
    apply Complex.ext <;> simp [u, v]

/-! ### The complex frame of a real basis -/

/-- The complex-linear map `ε_j ↦ b_j`, as a bounded real-linear function of the family `b`. -/
@[expose] def basisFrameL (r : ℕ) :
    (Fin r → Fin r → ℂ) →L[ℝ] ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) :=
  ∑ j : Fin r, ((ContinuousLinearMap.smulRightL ℂ (Fin r → ℂ) (Fin r → ℂ)
    (ContinuousLinearMap.proj j)).restrictScalars ℝ).comp
      (ContinuousLinearMap.proj j : (Fin r → Fin r → ℂ) →L[ℝ] (Fin r → ℂ))

/-- The complex frame `x ↦ Σ_j x_j • b_j` of a family `b`. -/
@[expose] def basisFrame (b : Fin r → Fin r → ℂ) : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ) := basisFrameL r b

theorem basisFrame_apply (b : Fin r → Fin r → ℂ) (x : Fin r → ℂ) :
    basisFrame b x = ∑ j, x j • b j := by
  simp [basisFrame, basisFrameL]

/-- The real frame underlying `basisFrame`. -/
@[expose] def realFrame (b : Fin r → Fin r → ℂ) : (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) :=
  (basisFrame b).restrictScalars ℝ

theorem realFrame_apply (b : Fin r → Fin r → ℂ) (x : Fin r → ℂ) :
    realFrame b x = basisFrame b x := rfl

theorem basisFrame_single (b : Fin r → Fin r → ℂ) (j : Fin r) :
    basisFrame b (Pi.single j 1) = b j := by
  classical
  rw [basisFrame_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- `basisFrame b` maps `ℝʳ` onto the real span of `b`. -/
theorem map_realSubspace_basisFrame (b : Fin r → Fin r → ℂ) :
    (realSubspace r).map (realFrame b : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) =
      Submodule.span ℝ (Set.range b) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change basisFrame b x ∈ _
    rw [basisFrame_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hxj : x j = (((x j).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hx j]
    rw [hxj, Complex.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, fun k ↦ ?_, basisFrame_single b j⟩
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]

/-- For a real basis of a maximal totally real plane the complex frame is injective. -/
theorem basisFrame_injective {b : Fin r → Fin r → ℂ} (hli : LinearIndependent ℝ b)
    (hmax : IsMaximalTotallyReal (imagUnit r) (Submodule.span ℝ (Set.range b))) :
    Function.Injective (basisFrame b) := by
  refine (injective_iff_map_eq_zero (basisFrame b)).2 fun x hx ↦ ?_
  change basisFrame b x = 0 at hx
  rw [basisFrame_apply] at hx
  let U : Fin r → ℂ := ∑ j, (x j).re • b j
  let W : Fin r → ℂ := ∑ j, (x j).im • b j
  have hUW : U + I • W = 0 := by
    rw [← hx]
    simp only [U, W, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [← Complex.re_add_im (x j)]
    rw [add_smul, ← Complex.coe_smul, mul_comm, mul_smul, ← Complex.coe_smul, smul_comm I]
  have hU : U ∈ Submodule.span ℝ (Set.range b) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hW : W ∈ Submodule.span ℝ (Set.range b) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hU' : U ∈ (Submodule.span ℝ (Set.range b)).map (imagUnit r) := by
    refine Submodule.mem_map.2 ⟨-W, Submodule.neg_mem _ hW, ?_⟩
    change I • (-W) = U
    rw [smul_neg]
    exact (eq_neg_of_add_eq_zero_left hUW).symm
  have hU0 : U = 0 := (Submodule.disjoint_def.1 hmax.disjoint) U hU hU'
  have hW0 : W = 0 := by
    rw [hU0, zero_add] at hUW
    have h := congrArg (fun y ↦ (-I) • y) hUW
    simpa [smul_smul] using h
  have hre := (Fintype.linearIndependent_iff.1 hli) (fun j ↦ (x j).re) hU0
  have him := (Fintype.linearIndependent_iff.1 hli) (fun j ↦ (x j).im) hW0
  funext j
  apply Complex.ext
  · simpa using hre j
  · simpa using him j

/-- For a real basis of a maximal totally real plane the real frame is invertible. -/
theorem isUnit_realFrame {b : Fin r → Fin r → ℂ} (hli : LinearIndependent ℝ b)
    (hmax : IsMaximalTotallyReal (imagUnit r) (Submodule.span ℝ (Set.range b))) :
    IsUnit (realFrame b) := by
  have hinj : Function.Injective (realFrame b : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) :=
    basisFrame_injective hli hmax
  let e := LinearEquiv.ofInjectiveEndo (realFrame b : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) hinj
  refine ⟨⟨realFrame b, LinearMap.toContinuousLinearMap (e.symm : (Fin r → ℂ) →ₗ[ℝ] _), ?_, ?_⟩,
    rfl⟩
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    change realFrame b (e.symm v) = v
    exact e.apply_symm_apply v
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    change e.symm (realFrame b v) = v
    exact e.symm_apply_apply v

/-- The projection field written through a frame: `B ∘ re ∘ B⁻¹`. -/
@[expose] def basisProjection (b : Fin r → Fin r → ℂ) : (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) :=
  realFrame b * realPartL r * Ring.inverse (realFrame b)

/-- **The projection onto a maximal totally real plane along its `I`-image** through a real basis. -/
theorem projection_eq_basisProjection {b : Fin r → Fin r → ℂ} (hli : LinearIndependent ℝ b)
    (hmax : IsMaximalTotallyReal (imagUnit r) (Submodule.span ℝ (Set.range b))) :
    (basisProjection b).toLinearMap = (Submodule.span ℝ (Set.range b)).projection
      ((Submodule.span ℝ (Set.range b)).map (imagUnit r)) hmax.isCompl := by
  have hinv (y : Fin r → ℂ) : Ring.inverse (realFrame b) (realFrame b y) = y := by
    have h : Ring.inverse (realFrame b) * realFrame b = 1 :=
      Ring.inverse_mul_cancel _ (isUnit_realFrame hli hmax)
    exact congrArg (fun T : (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) ↦ T y) h
  apply toLinearMap_eq_projection_of_apply hmax
  · intro x hx
    rw [← map_realSubspace_basisFrame] at hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    change realFrame b (realPartL r (Ring.inverse (realFrame b) (realFrame b y))) = realFrame b y
    rw [hinv, realPartL_of_mem hy]
  · intro x hx
    rw [← map_realSubspace_basisFrame] at hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    have hIy : I • realFrame b y = realFrame b (I • y) := by
      change I • basisFrame b y = basisFrame b (I • y)
      rw [map_smul]
    change realFrame b (realPartL r (Ring.inverse (realFrame b) (I • realFrame b y))) = 0
    rw [hIy, hinv, realPartL_I_smul_of_mem hy, map_zero]

/-- **Smooth dependence of the projection** on a smooth family of invertible frames. -/
theorem contDiffOn_basisProjection {U : Set ℂ} {b : ℂ → Fin r → Fin r → ℂ}
    (hb : ContDiffOn ℝ ∞ b U) (hunit : ∀ z ∈ U, IsUnit (realFrame (b z))) :
    ContDiffOn ℝ ∞ (fun z ↦ basisProjection (b z)) U := by
  have hB : ContDiffOn ℝ ∞ (fun z ↦ realFrame (b z)) U :=
    ((ContinuousLinearMap.restrictScalarsL ℂ (Fin r → ℂ) (Fin r → ℂ) ℝ ℝ).contDiff.comp
      (basisFrameL r).contDiff).comp_contDiffOn hb
  have hI : ContDiffOn ℝ ∞ (fun z ↦ Ring.inverse (realFrame (b z))) U := by
    intro z hz
    have h : ContDiffAt ℝ ∞ Ring.inverse
        (((hunit z hz).unit : ((Fin r → ℂ) →L[ℝ] (Fin r → ℂ))ˣ) : (Fin r → ℂ) →L[ℝ] (Fin r → ℂ)) :=
      contDiffAt_ringInverse ℝ _
    rw [IsUnit.unit_spec] at h
    exact h.comp_contDiffWithinAt z (hB z hz)
  exact (hB.mul contDiffOn_const).mul hI

/-- The real frame is continuous in the family. -/
theorem continuous_realFrame : Continuous fun b : Fin r → Fin r → ℂ ↦ realFrame b :=
  ((ContinuousLinearMap.restrictScalarsL ℂ (Fin r → ℂ) (Fin r → ℂ) ℝ ℝ).continuous.comp
    (basisFrameL r).continuous)

/-! ### Local smooth bases on the circle -/

/-- **Local smooth real bases** of a family of planes on the unit circle: every circle point has an
open neighbourhood in `ℂ` with a smooth family `b` of `r` vectors that, at every circle point of the
neighbourhood, is linearly independent over `ℝ` and spans the plane. -/
def HasLocalSmoothBases (Λ : Circle → Submodule ℝ (Fin r → ℂ)) : Prop :=
  ∀ z₀ : Circle, ∃ U : Set ℂ, IsOpen U ∧ (z₀ : ℂ) ∈ U ∧ ∃ b : ℂ → Fin r → Fin r → ℂ,
    ContDiffOn ℝ ∞ b U ∧ ∀ z : Circle, (z : ℂ) ∈ U →
      LinearIndependent ℝ (b z) ∧ Submodule.span ℝ (Set.range (b z)) = Λ z

variable {Λ : Circle → Submodule ℝ (Fin r → ℂ)}

open scoped Classical in
/-- The intrinsic projection field of a family of maximal totally real planes on the circle
(`0` off the circle). -/
@[expose] def circleProjection (Λ : Circle → Submodule ℝ (Fin r → ℂ))
    (hmax : ∀ z, IsMaximalTotallyReal (imagUnit r) (Λ z)) (z : ℂ) :
    (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) :=
  if hz : z ∈ sphere (0 : ℂ) 1 then
    LinearMap.toContinuousLinearMap ((Λ ⟨z, hz⟩).projection
      ((Λ ⟨z, hz⟩).map (imagUnit r)) (hmax ⟨z, hz⟩).isCompl)
  else 0

theorem circleProjection_circle (hmax : ∀ z, IsMaximalTotallyReal (imagUnit r) (Λ z))
    (z : Circle) : (circleProjection Λ hmax z).toLinearMap =
      (Λ z).projection ((Λ z).map (imagUnit r)) (hmax z).isCompl := by
  have hz : (z : ℂ) ∈ sphere (0 : ℂ) 1 := z.2
  rw [circleProjection, dite_eq_left hz]
  rfl

/-- **Local smooth bases give a smooth totally real boundary.** -/
theorem HasLocalSmoothBases.isSmoothTotallyRealBoundary
    (hmax : ∀ z, IsMaximalTotallyReal (imagUnit r) (Λ z)) (h : HasLocalSmoothBases Λ) :
    IsSmoothTotallyRealBoundary Λ := by
  refine isSmoothTotallyRealBoundary_of_contDiffOn (P := circleProjection Λ hmax)
    (U := sphere (0 : ℂ) 1) ?_ subset_rfl fun z ↦ ⟨hmax z, circleProjection_circle hmax z⟩
  intro z₀ hz₀
  obtain ⟨U, hU, hzU, b, hb, hbasis⟩ := h ⟨z₀, hz₀⟩
  let U' : Set ℂ := U ∩ (fun z ↦ realFrame (b z)) ⁻¹' {A | IsUnit A}
  have hU' : IsOpen U' :=
    (continuous_realFrame.comp_continuousOn hb.continuousOn).isOpen_inter_preimage hU
      Units.isOpen
  have hcirc : ∀ z : Circle, (z : ℂ) ∈ U → IsUnit (realFrame (b z)) := by
    intro z hz
    obtain ⟨hli, hspan⟩ := hbasis z hz
    exact isUnit_realFrame hli (hspan ▸ hmax z)
  have hz₀U' : z₀ ∈ U' := ⟨hzU, hcirc ⟨z₀, hz₀⟩ hzU⟩
  have hQ : ContDiffOn ℝ ∞ (fun z ↦ basisProjection (b z)) U' :=
    contDiffOn_basisProjection (hb.mono inter_subset_left) fun z hz ↦ hz.2
  have hQat : ContDiffAt ℝ ∞ (fun z ↦ basisProjection (b z)) z₀ :=
    hQ.contDiffAt (hU'.mem_nhds hz₀U')
  have heq : ∀ z ∈ sphere (0 : ℂ) 1 ∩ U, circleProjection Λ hmax z = basisProjection (b z) := by
    rintro z ⟨hz, hzU⟩
    obtain ⟨hli, hspan⟩ := hbasis ⟨z, hz⟩ hzU
    apply ContinuousLinearMap.coe_injective
    have hP := circleProjection_circle hmax ⟨z, hz⟩
    have hB := projection_eq_basisProjection hli (hspan ▸ hmax ⟨z, hz⟩)
    simp only at hP
    rw [hP]
    rw [hB]
    congr 1 <;> simp [hspan]
  refine hQat.contDiffWithinAt.congr_of_eventuallyEq ?_ (heq z₀ ⟨hz₀, hzU⟩)
  filter_upwards [inter_mem_nhdsWithin (sphere (0 : ℂ) 1) (hU.mem_nhds hzU)] with z hz
  exact heq z hz

/-! ### A continuous complex frame along the interval -/

/-- **Lebesgue-number gluing of local frames.** If every point of `[0, 1]` has a neighbourhood with
a continuous family of invertible complex frames mapping `ℝʳ` onto `Γ s`, there is one continuous
family of invertible complex frames on `[0, 1]` doing so. -/
theorem exists_interval_frame {Γ : ℝ → Submodule ℝ (Fin r → ℂ)}
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 t, ∃ B : ℝ → (Fin r → ℂ) →L[ℂ] (Fin r → ℂ),
      ContinuousOn B U ∧ ∀ s ∈ U, IsUnit (B s) ∧
        Γ s = (realSubspace r).map ((B s).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ))) :
    ∃ A : ℝ → (Fin r → ℂ) →L[ℂ] (Fin r → ℂ), ContinuousOn A (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (A t) ∧
        Γ t = (realSubspace r).map ((A t).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) := by
  classical
  choose! U hU B hB hBU using hloc
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ V ⊆ U t := fun t ht ↦ by
    obtain ⟨V, hVU, hVo, htV⟩ := _root_.mem_nhds_iff.1 (hU t ht)
    exact ⟨V, hVo, htV, hVU⟩
  choose! V hVo htV hVU using hint
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric (c := fun t : Icc (0 : ℝ) 1 ↦ V t)
    isCompact_Icc (fun t ↦ hVo t t.2) (fun t ht ↦ mem_iUnion.2 ⟨⟨t, ht⟩, htV t ht⟩)
  let P : ℝ → Prop := fun T ↦ ∃ A : ℝ → (Fin r → ℂ) →L[ℂ] (Fin r → ℂ),
    ContinuousOn A (Icc 0 T) ∧ ∀ t ∈ Icc (0 : ℝ) T, IsUnit (A t) ∧
      Γ t = (realSubspace r).map ((A t).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ))
  have h0 : P 0 := by
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨fun _ ↦ B 0 0, continuousOn_const, fun t ht ↦ ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact hBU 0 h0I 0 (mem_of_mem_nhds (hU 0 h0I))
  have hstep : ∀ T ∈ Icc (0 : ℝ) 1, P T → P (min (T + δ / 2) 1) := by
    intro T hT ⟨A, hA, hAΓ⟩
    obtain ⟨⟨c, hc⟩, hball⟩ := hcover T hT
    set T' := min (T + δ / 2) 1 with hT'
    have hTT' : T ≤ T' := le_min (by linarith) hT.2
    have hsub : Icc T T' ⊆ U c := by
      intro s hs
      apply hVU c hc
      apply hball
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [hs.1]
      · have : s ≤ T + δ / 2 := hs.2.trans (min_le_left _ _)
        linarith
    have hTU : T ∈ U c := hsub ⟨le_rfl, hTT'⟩
    obtain ⟨hBT, hΓT⟩ := hBU c hc T hTU
    let A' : ℝ → (Fin r → ℂ) →L[ℂ] (Fin r → ℂ) := fun s ↦
      if s ≤ T then A s else B c s * Ring.inverse (B c T) * A T
    have hAT := (hAΓ T ⟨hT.1, le_rfl⟩)
    have hinvT : Ring.inverse (B c T) * B c T = 1 := Ring.inverse_mul_cancel _ hBT
    have hglue : ∀ s ∈ Icc T T', A' s = B c s * Ring.inverse (B c T) * A T := by
      intro s hs
      by_cases hsT : s ≤ T
      · have : s = T := le_antisymm hsT hs.1
        subst this
        simp only [A', le_refl, ↓reduceIte]
        rw [Ring.mul_inverse_cancel _ hBT, one_mul]
      · simp only [A', hsT, ↓reduceIte]
    refine ⟨A', ?_, fun t ht ↦ ?_⟩
    · have hsplit : Icc (0 : ℝ) T' = Icc 0 T ∪ Icc T T' := (Icc_union_Icc_eq_Icc hT.1 hTT').symm
      rw [hsplit]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine hA.congr fun s hs ↦ ?_
        simp only [A', hs.2, ↓reduceIte]
      · refine ContinuousOn.congr ?_ hglue
        exact ((hB c hc).mono hsub).mul continuousOn_const |>.mul continuousOn_const
    · by_cases htT : t ≤ T
      · simp only [A', htT, ↓reduceIte]
        exact hAΓ t ⟨ht.1, htT⟩
      · have htI : t ∈ Icc T T' := ⟨le_of_lt (lt_of_not_ge htT), ht.2⟩
        rw [hglue t htI]
        obtain ⟨hBt, hΓt⟩ := hBU c hc t (hsub htI)
        have hinvU : IsUnit (Ring.inverse (B c T)) := by
          rw [← hBT.unit_spec, Ring.inverse_unit]
          exact Units.isUnit _
        refine ⟨(hBt.mul hinvU).mul hAT.1, ?_⟩
        rw [hΓt]
        have hmapT : (realSubspace r).map
            ((Ring.inverse (B c T) * A T).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) =
            realSubspace r := by
          have h1 : (realSubspace r).map
              ((Ring.inverse (B c T) * A T).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) =
              ((realSubspace r).map ((A T).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ))).map
                ((Ring.inverse (B c T)).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) := by
            rw [← Submodule.map_comp]
            congr 1
          rw [h1, ← hAT.2, hΓT, ← Submodule.map_comp]
          have h2 : ((Ring.inverse (B c T)).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)).comp
              ((B c T).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) = LinearMap.id := by
            refine LinearMap.ext fun v ↦ ?_
            exact congrArg (fun T : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ) ↦ T v) hinvT
          rw [h2, Submodule.map_id]
        have h3 : (realSubspace r).map
            ((B c t * Ring.inverse (B c T) * A T).restrictScalars ℝ :
              (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) =
            ((realSubspace r).map ((Ring.inverse (B c T) * A T).restrictScalars ℝ :
              (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ))).map
              ((B c t).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) := by
          rw [← Submodule.map_comp, mul_assoc]
          congr 1
        rw [h3, hmapT]
  have hk : ∀ k : ℕ, P (min (k * (δ / 2)) 1) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hmem : min (k * (δ / 2)) 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
      have h := hstep _ hmem ih
      have he : min (min (k * (δ / 2)) 1 + δ / 2) 1 = min (((k + 1 : ℕ) : ℝ) * (δ / 2)) 1 := by
        push_cast
        rcases le_total (k * (δ / 2)) 1 with hk1 | hk1
        · rw [min_eq_left hk1]
          ring_nf
        · rw [min_eq_right hk1, min_eq_right (by linarith),
            min_eq_right (by nlinarith)]
      rwa [he] at h
  obtain ⟨k, hk1⟩ := exists_nat_gt (2 / δ)
  have h1 : min (k * (δ / 2)) 1 = 1 := by
    apply min_eq_right
    have : 2 / δ * (δ / 2) = 1 := by field_simp
    nlinarith
  have := hk k
  rwa [h1] at this

/-- **The totally real loop of a smooth family on the circle.** -/
@[expose] def circleLoop (Λ : Circle → Submodule ℝ (Fin r → ℂ))
    (hmax : ∀ z, IsMaximalTotallyReal (imagUnit r) (Λ z)) (h : HasLocalSmoothBases Λ) :
    TotallyRealLoop (Fin r → ℂ) where
  toFun t := Λ (unitToCircle t)
  exists_frame := by
    classical
    let Γ : ℝ → Submodule ℝ (Fin r → ℂ) := fun s ↦ Λ (Circle.exp (2 * Real.pi * s))
    have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 t, ∃ B : ℝ → (Fin r → ℂ) →L[ℂ] (Fin r → ℂ),
        ContinuousOn B U ∧ ∀ s ∈ U, IsUnit (B s) ∧
          Γ s = (realSubspace r).map
            ((B s).restrictScalars ℝ : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ)) := by
      intro t _
      obtain ⟨U, hU, hzU, b, hb, hbasis⟩ := h (Circle.exp (2 * Real.pi * t))
      let e : ℝ → ℂ := fun s ↦ (Circle.exp (2 * Real.pi * s) : ℂ)
      have he : Continuous e :=
        continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
      refine ⟨e ⁻¹' U, (hU.preimage he).mem_nhds hzU, fun s ↦ basisFrame (b (e s)), ?_, ?_⟩
      · exact ((basisFrameL r).continuous.comp_continuousOn
          (hb.continuousOn.comp he.continuousOn fun s hs ↦ hs))
      · intro s hs
        obtain ⟨hli, hspan⟩ := hbasis (Circle.exp (2 * Real.pi * s)) hs
        have hm := hspan ▸ hmax (Circle.exp (2 * Real.pi * s))
        refine ⟨?_, ?_⟩
        · obtain ⟨u, hu⟩ := isUnit_realFrame hli hm
          have hinj := basisFrame_injective hli hm
          let eq := LinearEquiv.ofInjectiveEndo
            (basisFrame (b (e s)) : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)) hinj
          refine ⟨⟨basisFrame (b (e s)), LinearMap.toContinuousLinearMap
            (eq.symm : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)), ?_, ?_⟩, rfl⟩
          · refine ContinuousLinearMap.ext fun v ↦ ?_
            change basisFrame (b (e s)) (eq.symm v) = v
            exact eq.apply_symm_apply v
          · refine ContinuousLinearMap.ext fun v ↦ ?_
            change eq.symm (basisFrame (b (e s)) v) = v
            exact eq.symm_apply_apply v
        · change Λ _ = _
          rw [← hspan]
          exact (map_realSubspace_basisFrame (b (e s))).symm
    obtain ⟨A, hA, hAΓ⟩ := exists_interval_frame hloc
    have hunit : ∀ t : unitInterval, IsUnit (A t) := fun t ↦ (hAΓ t t.2).1
    let F : unitInterval → (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ) := fun t ↦
      ContinuousLinearEquiv.unitsEquiv ℂ (Fin r → ℂ) (hunit t).unit
    refine ⟨realSubspace r, realSubspace_isMaximalTotallyReal, F, ?_, fun t ↦ ?_⟩
    · have hc : Continuous fun t : unitInterval ↦ A t :=
        hA.comp_continuous continuous_subtype_val fun t ↦ t.2
      refine hc.congr fun t ↦ ?_
      exact (hunit t).unit_spec.symm
    · have h1 := (hAΓ t t.2).2
      have h2 : unitToCircle t = Circle.exp (2 * Real.pi * t) := unitToCircle_apply t
      change Λ (unitToCircle t) = _
      rw [h2]
      change Γ t = _
      rw [h1]
      congr 1
  toFun_zero_eq_toFun_one := by
    congr 1
    rw [unitToCircle_apply, unitToCircle_apply]
    simp

/-- The circle family of the loop is the given family. -/
theorem circlePlanes_circleLoop (hmax : ∀ z, IsMaximalTotallyReal (imagUnit r) (Λ z))
    (h : HasLocalSmoothBases Λ) (z : Circle) :
    circlePlanes (circleLoop Λ hmax h) z = Λ z := by
  obtain ⟨t, rfl⟩ := unitToCircle_surjective z
  have he : Circle.expLoop t = unitToCircle t := by
    rw [Circle.expLoop_apply, unitToCircle_apply]
  rw [← he, circlePlanes_expLoop]
  change Λ (unitToCircle t) = Λ (Circle.expLoop t)
  rw [he]

/-! ### Planes and bases transported by complex frames -/

section Transport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A complex-linear injective frame `V → ℂʳ` (for a complex structure `J` on `V` of real dimension
`2r`) maps a maximal totally real plane of `(V, J)` to a maximal totally real plane of `ℂʳ`. -/
theorem isMaximalTotallyReal_map_of_complex (J : V →L[ℝ] V) {L : Submodule ℝ V}
    (hL : IsMaximalTotallyReal (J : V →ₗ[ℝ] V) L) (hdim : Module.finrank ℝ V = 2 * r)
    {Gm : V →L[ℝ] (Fin r → ℂ)} (hG : Function.Injective Gm)
    (hGJ : ∀ v, Gm (J v) = Complex.I • Gm v) :
    IsMaximalTotallyReal (imagUnit r) (L.map (Gm : V →ₗ[ℝ] (Fin r → ℂ))) := by
  have hsurj : Function.Surjective Gm := by
    have hfin : Module.finrank ℝ V = Module.finrank ℝ (Fin r → ℂ) := by
      rw [hdim, Module.finrank_pi_fintype, Complex.finrank_real_complex]
      simp [mul_comm]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (Gm : V →ₗ[ℝ] (Fin r → ℂ)))).1 hG
  rw [isMaximalTotallyReal_iff]
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨l, hl, rfl⟩ hx'
    obtain ⟨y, ⟨l', hl', rfl⟩, hy⟩ := Submodule.mem_map.1 hx'
    change Complex.I • Gm l' = Gm l at hy
    rw [← hGJ] at hy
    have hll : J l' = l := hG hy
    have h0 : l = 0 := (Submodule.disjoint_def.1 hL.disjoint) l hl
      (Submodule.mem_map.2 ⟨l', hl', hll⟩)
    rw [h0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    obtain ⟨v, rfl⟩ := hsurj y
    have hv : v ∈ L ⊔ L.map (J : V →ₗ[ℝ] V) := by
      rw [hL.codisjoint.eq_top]
      exact Submodule.mem_top
    obtain ⟨l, hl, w, ⟨l', hl', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    refine Submodule.mem_sup.2 ⟨Gm l, ⟨l, hl, rfl⟩, Complex.I • Gm l', ?_, ?_⟩
    · exact Submodule.mem_map.2 ⟨Gm l', ⟨l', hl', rfl⟩, rfl⟩
    · change Gm l + Complex.I • Gm l' = Gm (l + J l')
      rw [map_add, hGJ]

omit [FiniteDimensional ℝ V] in
/-- A smooth injective frame field transporting a FIXED plane with a basis gives a smooth local real
basis of the transported planes. -/
theorem linearIndependent_frame_basis {L : Submodule ℝ V} (e : Module.Basis (Fin r) ℝ L)
    {Gm : V →L[ℝ] (Fin r → ℂ)} (hG : Function.Injective Gm) :
    LinearIndependent ℝ (fun j ↦ Gm (e j : V)) ∧
      Submodule.span ℝ (Set.range fun j ↦ Gm (e j : V)) = L.map (Gm : V →ₗ[ℝ] (Fin r → ℂ)) := by
  constructor
  · have h1 : LinearIndependent ℝ (fun j ↦ (e j : V)) :=
      e.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    exact h1.map' (Gm : V →ₗ[ℝ] (Fin r → ℂ)) (LinearMap.ker_eq_bot.2 hG)
  · have h2 : Submodule.span ℝ (Set.range fun j ↦ (e j : V)) = L := by
      rw [show (fun j ↦ (e j : V)) = L.subtype ∘ e from rfl, Set.range_comp, ← Submodule.map_span,
        e.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [show (fun j ↦ Gm (e j : V)) = (Gm : V →ₗ[ℝ] (Fin r → ℂ)) ∘ (fun j ↦ (e j : V)) from rfl,
      Set.range_comp, ← Submodule.map_span, h2]

end Transport

end JainFirst.Unconditional.Polygon.Caps.Excision
