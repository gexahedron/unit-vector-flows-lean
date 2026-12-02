module

public import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Smooth Lagrangian cap paths (Seidel §11g, Lemma 11.11, (11.39))

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g: the half-plane operator `D_{H,λ}`
of Lemma 11.11 is the `∂̄`-operator on `H` with boundary values `λ (ψ (s))` along `∂H`, for a path
`λ` of Lagrangian subspaces of `(V, ω_V, I_V)` whose end points are transverse; (11.39) calls such an
operator an *orientation operator* for the pair of end points, chosen arbitrarily. Here a cap path
from `Λs` to `Λe` is a smooth family of `J`-complex-linear automorphisms `frame x` of `V`, constant
outside `[-1, 1]`, with `frame x = 1` for `x ≤ -1`, whose images `Λs.map (frame x)` are Lagrangian and
end at `Λe`; the whole path (not only its end points) is kept as data.

**Terminal crossing.** Seidel's class `P_H Gr(V)` also asks that the pair `(λ, λ(1))` have NEGATIVE
DEFINITE crossing form at the end point; that condition serves to define the crossing count
`I_H(λ)` of (11.20) and to pass to `P_2 Gr(V)` by restriction. A `CapPath` is constant near its end
(crossing form `0` there), so the later index nodes (`cap-degree`, `polygon-index`) must first apply
the normalization allowed in the proofs of Lemma 11.11 and Proposition 11.13: deform the path, with
fixed transverse end points and hence without changing the index of the nondegenerate operator, to
one ending with a rotation `exp (α s I) λ(s₀)`, `α ∈ (-π, 0)` (11.21); the full path `frame` exported
here is what that deformation acts on.

* `CapPath Ω J Λs Λe`: the data; `CapPath.plane`, `CapPath.endMap : Λs ≃ₗ[ℝ] Λe`.
* `CapPath.nonempty`: for a compatible pair `(ω, J)` and transverse Lagrangian `Λs`, `Λe`, a cap path
  exists (explicit graph path `(1 - τ) • 1 + τ • B`, where `B` is the `J`-linear extension of
  `w ↦ σ (J w)` and `σ : J Λs ≃ Λe` inverts the projection along `Λs`; no spectral theorem).
* `CapPath.flip`: the same path preceded by the rotation `exp (π θ J)` in one complex line, whose end
  map differs from that of the original path by a reflection of `Λs`.
* `CapPath.exists_map_orientation`: for any orientations `o₀` of `Λs` and `o₁` of `Λe` there is a cap
  path whose end map sends `o₀` to `o₁` (orientation-compatible cap paths), for a nonempty index type;
* `CapPath.exists_map_basis_orientation`: the same for the orientations of any two bases, including
  the zero-dimensional case (both orientations are then the positive one).
-/

public noncomputable section

open Module Set TauCeti
open scoped ContDiff

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A smooth Lagrangian cap path** from `Λs` to `Λe`: a smooth family of `J`-complex-linear
automorphisms, the identity for `x ≤ -1` and constant for `x ≥ 1`, moving `Λs` through Lagrangian
subspaces to `Λe`. -/
structure CapPath (Ω : SymplecticForm V) (J : AlmostComplexStructure V) (Λs Λe : Submodule ℝ V) where
  /-- The frame at the boundary parameter `x`. -/
  frame : ℝ → V →L[ℝ] V
  /-- Its inverse. -/
  frameInv : ℝ → V →L[ℝ] V
  smooth : ContDiff ℝ ∞ frame
  smoothInv : ContDiff ℝ ∞ frameInv
  inv_frame : ∀ x v, frameInv x (frame x v) = v
  frame_inv : ∀ x v, frame x (frameInv x v) = v
  complexLinear : ∀ x v, frame x (J v) = J (frame x v)
  left : ∀ x, x ≤ -1 → frame x = ContinuousLinearMap.id ℝ V
  right : ∀ x, 1 ≤ x → frame x = frame 1
  lagrangian : ∀ x, Ω.IsLagrangian (Λs.map (frame x : V →ₗ[ℝ] V))
  map_one : Λs.map (frame 1 : V →ₗ[ℝ] V) = Λe

namespace CapPath

variable {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}
  (γ : CapPath Ω J Λs Λe)

/-- The Lagrangian plane at the boundary parameter `x`. -/
@[expose] def plane (x : ℝ) : Submodule ℝ V := Λs.map (γ.frame x : V →ₗ[ℝ] V)

theorem plane_isLagrangian (x : ℝ) : Ω.IsLagrangian (γ.plane x) := γ.lagrangian x

theorem frame_injective (x : ℝ) : Function.Injective (γ.frame x) := fun v w h ↦ by
  rw [← γ.inv_frame x v, h, γ.inv_frame x w]

theorem plane_of_le (x : ℝ) (hx : x ≤ -1) : γ.plane x = Λs := by
  rw [plane, γ.left x hx]
  exact Submodule.map_id Λs

theorem plane_of_ge (x : ℝ) (hx : 1 ≤ x) : γ.plane x = Λe := by
  rw [plane, γ.right x hx, γ.map_one]

/-- The end map `Λs ≃ Λe` of the path. -/
@[expose] def endMap : Λs ≃ₗ[ℝ] Λe :=
  (Submodule.equivMapOfInjective (γ.frame 1 : V →ₗ[ℝ] V) (γ.frame_injective 1) Λs).trans
    (LinearEquiv.ofEq _ _ γ.map_one)

theorem endMap_apply (w : Λs) : (γ.endMap w : V) = γ.frame 1 w := rfl

end CapPath


section Bilinear

variable (Ω : SymplecticForm V)

theorem symplectic_add_left (a b c : V) : Ω (a + b) c = Ω a c + Ω b c := by
  change Ω.toBilinForm (a + b) c = Ω.toBilinForm a c + Ω.toBilinForm b c
  rw [map_add, LinearMap.add_apply]

theorem symplectic_add_right (a b c : V) : Ω a (b + c) = Ω a b + Ω a c := by
  change Ω.toBilinForm a (b + c) = Ω.toBilinForm a b + Ω.toBilinForm a c
  rw [map_add]

theorem symplectic_sub_left (a b c : V) : Ω (a - b) c = Ω a c - Ω b c := by
  change Ω.toBilinForm (a - b) c = Ω.toBilinForm a c - Ω.toBilinForm b c
  rw [map_sub, LinearMap.sub_apply]

theorem symplectic_sub_right (a b c : V) : Ω a (b - c) = Ω a b - Ω a c := by
  change Ω.toBilinForm a (b - c) = Ω.toBilinForm a b - Ω.toBilinForm a c
  rw [map_sub]

theorem symplectic_smul_left (r : ℝ) (a b : V) : Ω (r • a) b = r * Ω a b := by
  change Ω.toBilinForm (r • a) b = r * Ω.toBilinForm a b
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem symplectic_smul_right (r : ℝ) (a b : V) : Ω a (r • b) = r * Ω a b := by
  change Ω.toBilinForm a (r • b) = r * Ω.toBilinForm a b
  rw [map_smul, smul_eq_mul]

theorem symplectic_neg_left (a b : V) : Ω (-a) b = -Ω a b := by
  change Ω.toBilinForm (-a) b = -Ω.toBilinForm a b
  rw [map_neg, LinearMap.neg_apply]

theorem symplectic_neg_right (a b : V) : Ω a (-b) = -Ω a b := by
  change Ω.toBilinForm a (-b) = -Ω.toBilinForm a b
  rw [map_neg]

end Bilinear

section Construction

variable {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}

/-- The linear interpolation between the identity and `B`. -/
@[expose] def interpolate (B : V →ₗ[ℝ] V) (τ : ℝ) : V →ₗ[ℝ] V := (1 - τ) • LinearMap.id + τ • B

theorem interpolate_apply (B : V →ₗ[ℝ] V) (τ : ℝ) (v : V) :
    interpolate B τ v = (1 - τ) • v + τ • B v := rfl

/-- **Isotropy along the graph path.** If `B` sends `Λs` into the Lagrangian `Λe` and `B - J`
preserves `Λs`, every interpolate `(1 - τ) • 1 + τ • B` sends `Λs` to an isotropic subspace. -/
theorem isIsotropic_map_interpolate (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs)
    (he : Ω.IsLagrangian Λe) (B : V →ₗ[ℝ] V) (hBe : ∀ w ∈ Λs, B w ∈ Λe)
    (hBs : ∀ w ∈ Λs, B w - J w ∈ Λs) (τ : ℝ) : Ω.IsIsotropic (Λs.map (interpolate B τ)) := by
  rw [SymplecticForm.isIsotropic_iff]
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
  have e1 : Ω w w' = 0 := hs.symplecticForm_apply_eq_zero hw hw'
  have e2 : Ω (B w) (B w') = 0 := he.symplecticForm_apply_eq_zero (hBe w hw) (hBe w' hw')
  have e3 : Ω w (B w' - J w') = 0 := hs.symplecticForm_apply_eq_zero hw (hBs w' hw')
  have e4 : Ω (B w - J w) w' = 0 := hs.symplecticForm_apply_eq_zero (hBs w hw) hw'
  have e5 : Ω w (J w') = Ω w' (J w) := hJ.associatedBilinForm_apply_swap w w'
  have e6 : -Ω (J w) w' = Ω w' (J w) := Ω.neg_eq (J w) w'
  rw [symplectic_sub_right] at e3
  rw [symplectic_sub_left] at e4
  simp only [interpolate_apply, symplectic_add_left, symplectic_add_right, symplectic_smul_left,
    symplectic_smul_right]
  linear_combination (1 - τ) ^ 2 * e1 + τ ^ 2 * e2 + (1 - τ) * τ * e3 + τ * (1 - τ) * e4 +
    (1 - τ) * τ * e5 - τ * (1 - τ) * e6

variable [FiniteDimensional ℝ V]

/-- **Injectivity on `Λs` along the graph path.** -/
theorem interpolate_injOn (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs) (B : V →ₗ[ℝ] V)
    (hBs : ∀ w ∈ Λs, B w - J w ∈ Λs) (τ : ℝ) {w : V} (hw : w ∈ Λs) (h : interpolate B τ w = 0) :
    w = 0 := by
  have hK : Disjoint Λs (Λs.map J.toLinearMap) :=
    (hs.isMaximalTotallyReal_of_compatible hJ).disjoint
  have hmem1 : τ • J w ∈ Λs := by
    have he : τ • J w = -((1 - τ) • w + τ • (B w - J w)) := by
      rw [interpolate_apply] at h
      rw [smul_sub]
      linear_combination (norm := module) h
    rw [he]
    exact Λs.neg_mem (Λs.add_mem (Λs.smul_mem _ hw) (Λs.smul_mem _ (hBs w hw)))
  have hmem2 : τ • J w ∈ Λs.map J.toLinearMap :=
    ⟨τ • w, Λs.smul_mem _ hw, by simp [J.apply_smul]⟩
  have h0 : τ • J w = 0 := (Submodule.disjoint_def.1 hK) _ hmem1 hmem2
  rcases smul_eq_zero.1 h0 with hτ | hJw
  · rw [interpolate_apply, hτ] at h
    simpa using h
  · exact J.injective (by rw [hJw, J.apply_zero])

/-- The image of `Λs` along the graph path has the dimension of `Λs`. -/
theorem finrank_map_interpolate (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs) (B : V →ₗ[ℝ] V)
    (hBs : ∀ w ∈ Λs, B w - J w ∈ Λs) (τ : ℝ) :
    finrank ℝ (Λs.map (interpolate B τ)) = finrank ℝ Λs := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro a b hab
  have h : interpolate B τ ((a : V) - b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 hab
  exact Subtype.ext (sub_eq_zero.1 (interpolate_injOn hJ hs B hBs τ (Λs.sub_mem a.2 b.2) h))

/-- **Lagrangian along the graph path.** -/
theorem isLagrangian_map_interpolate (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs)
    (he : Ω.IsLagrangian Λe) (B : V →ₗ[ℝ] V) (hBe : ∀ w ∈ Λs, B w ∈ Λe)
    (hBs : ∀ w ∈ Λs, B w - J w ∈ Λs) (τ : ℝ) : Ω.IsLagrangian (Λs.map (interpolate B τ)) :=
  (isIsotropic_map_interpolate hJ hs he B hBe hBs τ).isLagrangian_of_finrank
    (by rw [finrank_map_interpolate hJ hs B hBs τ, hs.two_mul_finrank])

/-- A `J`-linear map sending a Lagrangian `Λ` injectively to a Lagrangian is injective. -/
theorem injective_of_complexLinear (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs) (G : V →ₗ[ℝ] V)
    (hGJ : ∀ v, G (J v) = J (G v)) (hG : Ω.IsLagrangian (Λs.map G))
    (hinj : ∀ w ∈ Λs, G w = 0 → w = 0) : Function.Injective G := by
  have hmax := (hs.isMaximalTotallyReal_of_compatible hJ).isCompl
  have hdisj : Disjoint (Λs.map G) ((Λs.map G).map J.toLinearMap) :=
    (hG.isMaximalTotallyReal_of_compatible hJ).disjoint
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  -- `v = w + J w'` with `w, w' ∈ Λs`
  obtain ⟨k, hk, hkv⟩ : ∃ k ∈ Λs.map J.toLinearMap, Λs.projection _ hmax v + k = v :=
    ⟨_, (Λs.map J.toLinearMap).projection_apply_mem hmax.symm v,
      Submodule.projection_add_projection_eq_self hmax v⟩
  obtain ⟨w', hw', rfl⟩ := hk
  set w := Λs.projection _ hmax v with hwdef
  have hw : w ∈ Λs := Λs.projection_apply_mem hmax v
  have hsum : G w + J (G w') = 0 := by
    have := congrArg G hkv
    rw [map_add, hv] at this
    rw [← this]
    simp [hGJ]
  have hGw : G w = 0 := by
    have h1 : G w ∈ Λs.map G := ⟨w, hw, rfl⟩
    have h2 : G w ∈ (Λs.map G).map J.toLinearMap :=
      ⟨G (-w'), ⟨-w', Λs.neg_mem hw', rfl⟩, by
        rw [map_neg]
        change J (-G w') = G w
        rw [J.toLinearMap.map_neg]
        exact (neg_eq_of_add_eq_zero_left hsum)⟩
    exact (Submodule.disjoint_def.1 hdisj) _ h1 h2
  have hGw' : G w' = 0 := by
    rw [hGw, zero_add] at hsum
    exact J.injective (by rw [hsum, J.apply_zero])
  rw [← hkv, hinj w hw hGw, hinj w' hw' hGw']
  simp


/-- **The end map of the graph path.** For transverse Lagrangian subspaces `Λs`, `Λe` of a compatible
pair there is a `J`-linear `B` sending `Λs` into `Λe` with `B - J` preserving `Λs`: on `Λs`,
`B w = σ (J w)` where `σ : J Λs ≃ Λe` inverts the projection onto `J Λs` along `Λs`. -/
theorem exists_graphEnd (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs) (he : Ω.IsLagrangian Λe)
    (hT : Disjoint Λs Λe) :
    ∃ B : V →ₗ[ℝ] V, (∀ v, B (J v) = J (B v)) ∧ (∀ w ∈ Λs, B w ∈ Λe) ∧
      (∀ w ∈ Λs, B w - J w ∈ Λs) := by
  set K := Λs.map J.toLinearMap with hKdef
  have hmax : IsCompl Λs K := (hs.isMaximalTotallyReal_of_compatible hJ).isCompl
  let qe : Λe →ₗ[ℝ] K := (K.projectionOnto Λs hmax.symm).comp Λe.subtype
  have hqe : Function.Injective qe := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxs : (x : V) ∈ Λs := (Submodule.projectionOnto_apply_eq_zero_iff hmax.symm).1 hx
    exact Subtype.ext ((Submodule.disjoint_def.1 hT) _ hxs x.2)
  have hdim : finrank ℝ Λe = finrank ℝ K := by
    have h1 : finrank ℝ K = finrank ℝ Λs :=
      (Submodule.equivMapOfInjective J.toLinearMap J.injective Λs).finrank_eq.symm
    have h2 := hs.two_mul_finrank
    have h3 := he.two_mul_finrank
    omega
  let e := qe.linearEquivOfInjective hqe hdim
  let jK : Λs →ₗ[ℝ] K := (Submodule.equivMapOfInjective J.toLinearMap J.injective Λs).toLinearMap
  let B₀ : Λs →ₗ[ℝ] V := Λe.subtype ∘ₗ e.symm.toLinearMap ∘ₗ jK
  have hB₀e : ∀ w : Λs, B₀ w ∈ Λe := fun w ↦ (e.symm (jK w)).2
  have hB₀s : ∀ w : Λs, B₀ w - J w ∈ Λs := by
    intro w
    apply (Submodule.projectionOnto_apply_eq_zero_iff hmax.symm).1
    have h1 : K.projectionOnto Λs hmax.symm (B₀ w) = jK w := e.apply_symm_apply (jK w)
    have hJw : J w ∈ K := ⟨w, w.2, rfl⟩
    have h2 : K.projectionOnto Λs hmax.symm (J w) = jK w := by
      rw [Submodule.projectionOnto_apply_of_mem_left hmax.symm hJw]
      rfl
    rw [map_sub, h1, h2, sub_self]
  let P : V →ₗ[ℝ] Λs := Λs.projectionOnto K hmax
  let B : V →ₗ[ℝ] V := B₀ ∘ₗ P + J.toLinearMap ∘ₗ B₀ ∘ₗ P ∘ₗ (-J.toLinearMap)
  have hBapp : ∀ v, B v = B₀ (P v) + J (B₀ (P (-J v))) := fun v ↦ rfl
  have hBs : ∀ w (hw : w ∈ Λs), B w = B₀ ⟨w, hw⟩ := by
    intro w hw
    have h1 : P w = ⟨w, hw⟩ := Submodule.projectionOnto_apply_of_mem_left hmax hw
    have hK' : -J w ∈ K := ⟨-w, Λs.neg_mem hw, by simp⟩
    have h2 : P (-J w) = 0 := Submodule.projectionOnto_apply_of_mem_right hmax hK'
    rw [hBapp, h1, h2, map_zero, J.apply_zero, add_zero]
  refine ⟨B, fun v ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [hBapp, hBapp, J.apply_apply, neg_neg, J.apply_add, J.apply_apply]
    have hn : B₀ (P (-J v)) = -B₀ (P (J v)) := by rw [map_neg, map_neg]
    rw [hn, neg_neg, add_comm]
  · rw [hBs w hw]
    exact hB₀e _
  · rw [hBs w hw]
    exact hB₀s _

/-- The smooth transition `[-1, 1] → [0, 1]` of a cap path. -/
@[expose] def capTransition (x : ℝ) : ℝ := Real.smoothTransition ((x + 1) / 2)

omit [FiniteDimensional ℝ V] in
theorem capTransition_contDiff : ContDiff ℝ ∞ capTransition :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

omit [FiniteDimensional ℝ V] in
theorem capTransition_of_le {x : ℝ} (hx : x ≤ -1) : capTransition x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

omit [FiniteDimensional ℝ V] in
theorem capTransition_of_ge {x : ℝ} (hx : 1 ≤ x) : capTransition x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- In finite dimensions an injective continuous linear endomorphism is a unit. -/
theorem isUnit_of_injective {F : V →L[ℝ] V} (hF : Function.Injective F) : IsUnit F := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hsurj : Function.Surjective (F : V →ₗ[ℝ] V) := LinearMap.injective_iff_surjective.1 hF
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hF, hsurj⟩

/-- A smooth family of invertible operators has a smooth family of inverses. -/
theorem contDiff_ringInverse {F : ℝ → V →L[ℝ] V} (hF : ContDiff ℝ ∞ F)
    (hu : ∀ x, IsUnit (F x)) : ContDiff ℝ ∞ (fun x ↦ Ring.inverse (F x)) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨u, hux⟩ := hu x
  have h := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hux] at h
  exact h.comp x hF.contDiffAt

/-- **A cap path from a smooth family of injective `J`-linear frames.** -/
@[expose] def ofFrame (F : ℝ → V →L[ℝ] V) (hF : ContDiff ℝ ∞ F) (hinj : ∀ x, Function.Injective (F x))
    (hJF : ∀ x v, F x (J v) = J (F x v)) (hleft : ∀ x, x ≤ -1 → F x = ContinuousLinearMap.id ℝ V)
    (hright : ∀ x, 1 ≤ x → F x = F 1) (hlag : ∀ x, Ω.IsLagrangian (Λs.map (F x : V →ₗ[ℝ] V)))
    (hone : Λs.map (F 1 : V →ₗ[ℝ] V) = Λe) : CapPath Ω J Λs Λe where
  frame := F
  frameInv x := Ring.inverse (F x)
  smooth := hF
  smoothInv := contDiff_ringInverse hF fun x ↦ isUnit_of_injective (hinj x)
  inv_frame x v :=
    congrArg (fun T : V →L[ℝ] V ↦ T v) (Ring.inverse_mul_cancel _ (isUnit_of_injective (hinj x)))
  frame_inv x v :=
    congrArg (fun T : V →L[ℝ] V ↦ T v) (Ring.mul_inverse_cancel _ (isUnit_of_injective (hinj x)))
  complexLinear := hJF
  left := hleft
  right := hright
  lagrangian := hlag
  map_one := hone

theorem ofFrame_frame (F : ℝ → V →L[ℝ] V) (hF : ContDiff ℝ ∞ F)
    (hinj : ∀ x, Function.Injective (F x)) (hJF : ∀ x v, F x (J v) = J (F x v))
    (hleft : ∀ x, x ≤ -1 → F x = ContinuousLinearMap.id ℝ V) (hright : ∀ x, 1 ≤ x → F x = F 1)
    (hlag : ∀ x, Ω.IsLagrangian (Λs.map (F x : V →ₗ[ℝ] V))) (hone : Λs.map (F 1 : V →ₗ[ℝ] V) = Λe) :
    (ofFrame (Λe := Λe) F hF hinj hJF hleft hright hlag hone).frame = F := rfl

/-- **Existence of cap paths** for transverse Lagrangian end planes of a compatible pair: the graph
path `x ↦ (1 - λ x) • 1 + λ x • B`. -/
theorem exists_graphCapPath (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs) (he : Ω.IsLagrangian Λe)
    (hT : Disjoint Λs Λe) :
    ∃ γ : CapPath Ω J Λs Λe, ∃ B : V →ₗ[ℝ] V, (∀ w ∈ Λs, B w ∈ Λe) ∧
      (∀ w ∈ Λs, B w - J w ∈ Λs) ∧
      ∀ x w, γ.frame x w = interpolate B (capTransition x) w := by
  obtain ⟨B, hBJ, hBe, hBs⟩ := exists_graphEnd hJ hs he hT
  let Bc : V →L[ℝ] V := LinearMap.toContinuousLinearMap B
  let F : ℝ → V →L[ℝ] V := fun x ↦
    (1 - capTransition x) • ContinuousLinearMap.id ℝ V + capTransition x • Bc
  have hFL : ∀ x, (F x : V →ₗ[ℝ] V) = interpolate B (capTransition x) := fun x ↦ by
    ext v
    rfl
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_const.sub capTransition_contDiff).smul contDiff_const).add
      (capTransition_contDiff.smul contDiff_const)
  have hlag : ∀ x, Ω.IsLagrangian (Λs.map (F x : V →ₗ[ℝ] V)) := fun x ↦ by
    rw [hFL]
    exact isLagrangian_map_interpolate hJ hs he B hBe hBs _
  have hJF : ∀ x v, F x (J v) = J (F x v) := fun x v ↦ by
    change (1 - capTransition x) • J v + capTransition x • B (J v) =
      J ((1 - capTransition x) • v + capTransition x • B v)
    rw [hBJ, J.apply_add, J.apply_smul, J.apply_smul]
  have hinj : ∀ x, Function.Injective (F x) := fun x ↦ by
    have h := injective_of_complexLinear hJ hs (F x : V →ₗ[ℝ] V) (hJF x) (hlag x) (fun w hw hw0 ↦
      interpolate_injOn hJ hs B hBs (capTransition x) hw (by rw [← hFL]; exact hw0))
    exact h
  have hex : ∃ γ : CapPath Ω J Λs Λe, γ.frame = F := by
    refine ⟨ofFrame F hF hinj hJF (fun x hx ↦ ?_) (fun x hx ↦ ?_) hlag ?_, rfl⟩
    · ext v
      simp [F, capTransition_of_le hx]
    · simp only [F, capTransition_of_ge hx, capTransition_of_ge le_rfl]
    · have h1 : (F 1 : V →ₗ[ℝ] V) = B := by
        ext v
        simp [F, Bc, capTransition_of_ge le_rfl]
      rw [h1]
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact hBe w hw
      · have h2 := finrank_map_interpolate hJ hs B hBs 1
        have h3 : interpolate B 1 = B := by
          ext v
          simp [interpolate_apply]
        rw [h3] at h2
        rw [h2]
        have h4 := hs.two_mul_finrank
        have h5 := he.two_mul_finrank
        omega
  obtain ⟨γ, hγ⟩ := hex
  refine ⟨γ, B, hBe, hBs, fun x w ↦ ?_⟩
  rw [hγ]
  exact DFunLike.congr_fun (hFL x) w

/-- The graph-interpolation cap, with the half-plane end convention. -/
def graphCapPath (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs) (he : Ω.IsLagrangian Λe)
    (hT : Disjoint Λs Λe) : CapPath Ω J Λs Λe :=
  (exists_graphCapPath hJ hs he hT).choose

/-- The graph-interpolation construction gives a cap path for any transverse
Lagrangian pair. -/
theorem CapPath.nonempty (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs) (he : Ω.IsLagrangian Λe)
    (hT : Disjoint Λs Λe) : Nonempty (CapPath Ω J Λs Λe) :=
  ⟨graphCapPath hJ hs he hT⟩

end Construction

/-- The graph-interpolation cap planes depend only on the two end planes and their
complex structure. The model forms can be chosen independently on either side. -/
theorem graphCapPath_plane_map {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}
    {Ω' : SymplecticForm V'} {J' : AlmostComplexStructure V'} {Λs' Λe' : Submodule ℝ V'}
    (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs) (he : Ω.IsLagrangian Λe) (hT : Disjoint Λs Λe)
    (hJ' : Ω'.Compatible J') (hs' : Ω'.IsLagrangian Λs') (he' : Ω'.IsLagrangian Λe')
    (hT' : Disjoint Λs' Λe') (A : V ≃L[ℝ] V')
    (hA : ∀ v, A (J v) = J' (A v)) (hAs : Λs.map A.toLinearMap = Λs')
    (hAe : Λe.map A.toLinearMap = Λe') (x : ℝ) :
    ((graphCapPath hJ hs he hT).plane x).map A.toLinearMap = (graphCapPath hJ' hs' he' hT').plane x := by
  obtain ⟨B, hBe, hBs, hB⟩ := (exists_graphCapPath hJ hs he hT).choose_spec
  obtain ⟨B', hB'e, hB's, hB'⟩ := (exists_graphCapPath hJ' hs' he' hT').choose_spec
  have hc : ∀ w ∈ Λs, B' (A w) = A (B w) := by
    intro w hw
    have hw' : A w ∈ Λs' := hAs ▸ Submodule.mem_map_of_mem hw
    have heq : B' (A w) - A (B w) =
        (B' (A w) - J' (A w)) - A (B w - J w) := by
      rw [map_sub, hA]
      abel
    apply sub_eq_zero.mp
    apply (Submodule.disjoint_def.mp hT') _
    · rw [heq]
      exact Λs'.sub_mem (hB's _ hw') (hAs ▸ Submodule.mem_map_of_mem (hBs _ hw))
    · exact Λe'.sub_mem (hB'e _ hw') (hAe ▸ Submodule.mem_map_of_mem (hBe _ hw))
  have hframe (w : V) (hw : w ∈ Λs) :
      A ((graphCapPath hJ hs he hT).frame x w) = (graphCapPath hJ' hs' he' hT').frame x (A w) := by
    unfold graphCapPath
    rw [hB, hB', interpolate_apply, interpolate_apply, hc w hw, map_add, map_smul, map_smul]
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
    exact Submodule.mem_map.mpr ⟨A w, hAs ▸ Submodule.mem_map_of_mem hw, (hframe w hw).symm⟩
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    rw [← hAs] at hu
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
    exact Submodule.mem_map.mpr ⟨(graphCapPath hJ hs he hT).frame x w,
      Submodule.mem_map_of_mem hw, hframe w hw⟩

section Rotation

variable [FiniteDimensional ℝ V] {Ω : SymplecticForm V} {J : AlmostComplexStructure V}
  {Λs Λe : Submodule ℝ V}

variable (Ω J) in
/-- The rotation `exp (π θ J)` of the complex line `ℝ e ⊕ ℝ J e` (orthogonal for `Ω(·, J ·)`),
identity on its orthogonal complement: `v ↦ v + (c - 1) • P v + s • J (P v)` with `c = cos (π θ)`,
`s = sin (π θ)`, `P v = Ω(v, J e) • e - Ω(v, e) • J e`. -/
@[expose] def lineRotation (e : V) (θ : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V +
    (Real.cos (Real.pi * θ) - 1) • LinearMap.toContinuousLinearMap
      ((Ω.toBilinForm.flip (J e)).smulRight e - (Ω.toBilinForm.flip e).smulRight (J e)) +
    Real.sin (Real.pi * θ) • LinearMap.toContinuousLinearMap
      ((Ω.toBilinForm.flip (J e)).smulRight (J e) + (Ω.toBilinForm.flip e).smulRight e)

theorem lineRotation_apply' (e : V) (θ : ℝ) (v : V) :
    lineRotation Ω J e θ v = v +
      ((Real.cos (Real.pi * θ) - 1) * Ω v (J e) + Real.sin (Real.pi * θ) * Ω v e) • e +
      (-(Real.cos (Real.pi * θ) - 1) * Ω v e + Real.sin (Real.pi * θ) * Ω v (J e)) • J e := by
  simp [lineRotation, LinearMap.smulRight_apply]
  module

theorem contDiff_lineRotation (e : V) : ContDiff ℝ ∞ (lineRotation Ω J e) :=
  (contDiff_const.add (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
    contDiff_const).smul contDiff_const)).add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

theorem lineRotation_zero (e : V) : lineRotation Ω J e 0 = ContinuousLinearMap.id ℝ V := by
  ext v
  rw [lineRotation_apply']
  simp

theorem lineRotation_complexLinear (hJ : Ω.Compatible J) (e : V) (θ : ℝ) (v : V) :
    lineRotation Ω J e θ (J v) = J (lineRotation Ω J e θ v) := by
  have h1 : Ω (J v) (J e) = Ω v e := hJ.invariant_apply v e
  have h2 : Ω (J v) e = -Ω v (J e) := by
    have h := hJ.invariant_apply (J v) e
    rw [J.apply_apply, symplectic_neg_left] at h
    linarith
  rw [lineRotation_apply', lineRotation_apply', h1, h2, J.apply_add, J.apply_add, J.apply_smul,
    J.apply_smul, J.apply_apply]
  module

/-- **The line rotation preserves `Ω`.** -/
theorem lineRotation_symplectic {e : V} (hee : Ω e (J e) = 1) (θ : ℝ)
    (u v : V) : Ω (lineRotation Ω J e θ u) (lineRotation Ω J e θ v) = Ω u v := by
  have h1 : Ω e v = -Ω v e := by linarith [Ω.neg_eq v e]
  have h2 : Ω (J e) v = -Ω v (J e) := by linarith [Ω.neg_eq v (J e)]
  have h3 : Ω e e = 0 := Ω.self_eq_zero e
  have h4 : Ω (J e) (J e) = 0 := Ω.self_eq_zero (J e)
  have h5 : Ω (J e) e = -1 := by linarith [Ω.neg_eq e (J e)]
  rw [lineRotation_apply', lineRotation_apply']
  simp only [symplectic_add_left, symplectic_add_right, symplectic_smul_left, symplectic_smul_right,
    h1, h2, h3, h4, h5, hee]
  linear_combination (Ω u e * Ω v (J e) - Ω u (J e) * Ω v e) *
    Real.sin_sq_add_cos_sq (Real.pi * θ)

theorem lineRotation_injective {e : V} (hee : Ω e (J e) = 1) (θ : ℝ) :
    Function.Injective (lineRotation Ω J e θ) := by
  intro a b hab
  have hab' : lineRotation Ω J e θ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  refine sub_eq_zero.1 (Ω.separatingRight (a - b) fun x ↦ ?_)
  have h := lineRotation_symplectic hee θ x (a - b)
  rw [hab'] at h
  have h0 : Ω (lineRotation Ω J e θ x) 0 = 0 := map_zero (Ω.toBilinForm (lineRotation Ω J e θ x))
  exact h.symm.trans h0

theorem lineRotation_one_apply (hs : Ω.IsLagrangian Λs) {e w : V} (he : e ∈ Λs) (hw : w ∈ Λs) :
    lineRotation Ω J e 1 w = w + (-2 * Ω w (J e)) • e := by
  rw [lineRotation_apply', mul_one, Real.cos_pi, Real.sin_pi,
    hs.symplecticForm_apply_eq_zero hw he]
  module

theorem finrank_map_lineRotation {e : V} (hee : Ω e (J e) = 1) (θ : ℝ) :
    finrank ℝ (Λs.map (lineRotation Ω J e θ : V →ₗ[ℝ] V)) = finrank ℝ Λs :=
  (Submodule.equivMapOfInjective _ (lineRotation_injective hee θ) Λs).finrank_eq.symm

theorem isLagrangian_map_lineRotation (hs : Ω.IsLagrangian Λs) {e : V} (hee : Ω e (J e) = 1)
    (θ : ℝ) : Ω.IsLagrangian (Λs.map (lineRotation Ω J e θ : V →ₗ[ℝ] V)) := by
  refine SymplecticForm.IsIsotropic.isLagrangian_of_finrank ?_ ?_
  · rw [SymplecticForm.isIsotropic_iff]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    change Ω (lineRotation Ω J e θ w) (lineRotation Ω J e θ w') = 0
    rw [lineRotation_symplectic hee]
    exact hs.symplecticForm_apply_eq_zero hw hw'
  · rw [finrank_map_lineRotation hee, hs.two_mul_finrank]

theorem map_lineRotation_one (hs : Ω.IsLagrangian Λs) {e : V} (he : e ∈ Λs) (hee : Ω e (J e) = 1) :
    Λs.map (lineRotation Ω J e 1 : V →ₗ[ℝ] V) = Λs := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (finrank_map_lineRotation hee 1)
  rintro _ ⟨w, hw, rfl⟩
  change lineRotation Ω J e 1 w ∈ Λs
  rw [lineRotation_one_apply hs he hw]
  exact Λs.add_mem hw (Λs.smul_mem _ he)

omit [FiniteDimensional ℝ V] in
/-- A nonzero subspace contains a unit vector `e` with `Ω(e, J e) = 1` for a compatible structure. -/
theorem exists_unit_mem (hJ : Ω.Compatible J) (hne : Λs ≠ ⊥) : ∃ e ∈ Λs, Ω e (J e) = 1 := by
  obtain ⟨e₀, he₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < Ω e₀ (J e₀) := hJ.associated_pos hne₀
  set r := Real.sqrt (Ω e₀ (J e₀)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  refine ⟨r⁻¹ • e₀, Λs.smul_mem _ he₀, ?_⟩
  rw [J.apply_smul, symplectic_smul_left, symplectic_smul_right]
  have hsq : r ^ 2 = Ω e₀ (J e₀) := Real.sq_sqrt hpos.le
  field_simp
  linarith

end Rotation

section Flip

variable [FiniteDimensional ℝ V] {Ω : SymplecticForm V} {J : AlmostComplexStructure V}
  {Λs Λe : Submodule ℝ V}

/-- The frame of the flipped path: the line rotation for `x ∈ [-1, 0]`, then the original path
reparametrized to `[0, 1]`. -/
@[expose] def flipFrame (γ : CapPath Ω J Λs Λe) (e : V) (x : ℝ) : V →L[ℝ] V :=
  (γ.frame (2 * x - 1)).comp (lineRotation Ω J e (Real.smoothTransition (x + 1)))

theorem flipFrame_contDiff (γ : CapPath Ω J Λs Λe) (e : V) : ContDiff ℝ ∞ (flipFrame γ e) :=
  (γ.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).clm_comp
    ((contDiff_lineRotation e).comp (Real.smoothTransition.contDiff.comp
      (contDiff_id.add contDiff_const)))

theorem flipFrame_of_pos (γ : CapPath Ω J Λs Λe) (e : V) {x : ℝ} (hx : 0 ≤ x) :
    flipFrame γ e x = (γ.frame (2 * x - 1)).comp (lineRotation Ω J e 1) := by
  rw [flipFrame, Real.smoothTransition.one_of_one_le (by linarith)]

theorem flipFrame_of_nonpos (γ : CapPath Ω J Λs Λe) (e : V) {x : ℝ} (hx : x ≤ 0) :
    flipFrame γ e x = lineRotation Ω J e (Real.smoothTransition (x + 1)) := by
  rw [flipFrame, γ.left _ (by linarith)]
  rfl

theorem map_flipFrame_of_pos (hs : Ω.IsLagrangian Λs) (γ : CapPath Ω J Λs Λe) {e : V}
    (he : e ∈ Λs) (hee : Ω e (J e) = 1) {x : ℝ} (hx : 0 ≤ x) :
    Λs.map (flipFrame γ e x : V →ₗ[ℝ] V) = γ.plane (2 * x - 1) := by
  rw [flipFrame_of_pos γ e hx]
  change Λs.map ((γ.frame (2 * x - 1) : V →ₗ[ℝ] V) ∘ₗ (lineRotation Ω J e 1 : V →ₗ[ℝ] V)) = _
  rw [Submodule.map_comp, map_lineRotation_one hs he hee]
  rfl

/-- **The flipped cap path**: the line rotation `exp (π θ J)` (which reverses the orientation of
`Λs`) followed by `γ`. -/
@[expose] def CapPath.flip (γ : CapPath Ω J Λs Λe) (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs) {e : V}
    (he : e ∈ Λs) (hee : Ω e (J e) = 1) : CapPath Ω J Λs Λe :=
  ofFrame (flipFrame γ e) (flipFrame_contDiff γ e)
    (fun x ↦ (γ.frame_injective _).comp (lineRotation_injective hee _))
    (fun x v ↦ by
      change γ.frame _ (lineRotation Ω J e _ (J v)) = J (γ.frame _ (lineRotation Ω J e _ v))
      rw [lineRotation_complexLinear hJ, γ.complexLinear])
    (fun x hx ↦ by
      rw [flipFrame_of_nonpos γ e (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), lineRotation_zero])
    (fun x hx ↦ by
      rw [flipFrame_of_pos γ e (by linarith), flipFrame_of_pos γ e zero_le_one,
        γ.right _ (by linarith), γ.right (2 * 1 - 1) (by norm_num)])
    (fun x ↦ by
      rcases le_or_gt x 0 with hx | hx
      · rw [flipFrame_of_nonpos γ e hx]
        exact isLagrangian_map_lineRotation hs hee _
      · rw [map_flipFrame_of_pos hs γ he hee hx.le]
        exact γ.plane_isLagrangian _)
    (by
      rw [map_flipFrame_of_pos hs γ he hee zero_le_one]
      exact γ.plane_of_ge _ (by norm_num))

theorem CapPath.flip_frame_one (γ : CapPath Ω J Λs Λe) (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs)
    {e : V} (he : e ∈ Λs) (hee : Ω e (J e) = 1) (v : V) :
    (γ.flip hJ hs he hee).frame 1 v = γ.frame 1 (lineRotation Ω J e 1 v) := by
  change flipFrame γ e 1 v = _
  rw [flipFrame_of_pos γ e zero_le_one]
  norm_num

/-- The reflection of `Λs` in the hyperplane `Ω(·, J e) = 0`, as a linear form and vector. -/
@[expose] def lineReflectionForm (Ω : SymplecticForm V) (J : AlmostComplexStructure V)
    (Λs : Submodule ℝ V) (e : V) : Module.Dual ℝ Λs :=
  (-2 : ℝ) • (Ω.toBilinForm.flip (J e)).comp Λs.subtype

omit [FiniteDimensional ℝ V] in
theorem lineReflectionForm_apply (e : V) (w : Λs) :
    lineReflectionForm Ω J Λs e w = -2 * Ω w (J e) := rfl

omit [FiniteDimensional ℝ V] in
theorem isUnit_lineReflection {e : V} (he : e ∈ Λs) (hee : Ω e (J e) = 1) :
    IsUnit (1 + lineReflectionForm Ω J Λs e ⟨e, he⟩) := by
  rw [lineReflectionForm_apply]
  change IsUnit (1 + -2 * Ω e (J e))
  rw [hee]
  norm_num

/-- The reflection `ρ(1)|Λs`, of determinant `-1`. -/
@[expose] def lineReflection {e : V} (he : e ∈ Λs) (hee : Ω e (J e) = 1) : Λs ≃ₗ[ℝ] Λs :=
  LinearEquiv.dilatransvection (isUnit_lineReflection (Ω := Ω) (J := J) he hee)

theorem lineReflection_apply (hs : Ω.IsLagrangian Λs) {e : V} (he : e ∈ Λs)
    (hee : Ω e (J e) = 1) (w : Λs) :
    (lineReflection he hee w : V) = lineRotation Ω J e 1 w := by
  rw [lineReflection, LinearEquiv.dilatransvection.apply, lineRotation_one_apply hs he w.2,
    lineReflectionForm_apply]
  rfl

theorem det_lineReflection {e : V} (he : e ∈ Λs) (hee : Ω e (J e) = 1) :
    LinearMap.det (lineReflection (Ω := Ω) (J := J) he hee : Λs →ₗ[ℝ] Λs) < 0 := by
  rw [lineReflection, LinearEquiv.dilatransvection.coe_toLinearMap, LinearMap.transvection.det,
    lineReflectionForm_apply]
  change 1 + -2 * Ω e (J e) < 0
  rw [hee]
  norm_num

theorem CapPath.flip_endMap (γ : CapPath Ω J Λs Λe) (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs)
    {e : V} (he : e ∈ Λs) (hee : Ω e (J e) = 1) :
    (γ.flip hJ hs he hee).endMap = (lineReflection he hee).trans γ.endMap := by
  ext w
  rw [CapPath.endMap_apply, CapPath.flip_frame_one, LinearEquiv.trans_apply, CapPath.endMap_apply,
    lineReflection_apply hs he hee]

theorem orientation_map_trans {ι M N P : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [AddCommGroup P] [Module ℝ P] (e₁ : M ≃ₗ[ℝ] N) (e₂ : N ≃ₗ[ℝ] P)
    (x : Orientation ℝ M ι) :
    Orientation.map ι (e₁.trans e₂) x = Orientation.map ι e₂ (Orientation.map ι e₁ x) := by
  induction x using Module.Ray.ind with
  | h v hv =>
    rw [Orientation.map_apply, Orientation.map_apply, Orientation.map_apply]
    congr 1

/-- **Orientation-compatible cap paths exist** (the choice of §3.5 of the gate2-caps plan): for any
orientations `o₀` of `Λs` and `o₁` of `Λe` there is a cap path whose end map sends `o₀` to `o₁`. -/
theorem CapPath.exists_map_orientation (hJ : Ω.Compatible J) (hs : Ω.IsLagrangian Λs)
    (he : Ω.IsLagrangian Λe) (hT : Disjoint Λs Λe) {ι : Type*} [Fintype ι] [Nonempty ι]
    (hι : Fintype.card ι = finrank ℝ Λs) (o₀ : Orientation ℝ Λs ι) (o₁ : Orientation ℝ Λe ι) :
    ∃ γ : CapPath Ω J Λs Λe, Orientation.map ι γ.endMap o₀ = o₁ := by
  obtain ⟨γ⟩ := CapPath.nonempty hJ hs he hT
  have hne : Λs ≠ ⊥ := by
    intro h
    have h0 : finrank ℝ Λs = 0 := by rw [h, finrank_bot]
    have := Fintype.card_pos (α := ι)
    omega
  obtain ⟨e, heΛ, hee⟩ := exists_unit_mem hJ hne
  have hι' : Fintype.card ι = finrank ℝ Λe := by
    have h1 := hs.two_mul_finrank
    have h2 := he.two_mul_finrank
    omega
  rcases Orientation.eq_or_eq_neg (Orientation.map ι γ.endMap o₀) o₁ hι' with h | h
  · exact ⟨γ, h⟩
  · refine ⟨γ.flip hJ hs heΛ hee, ?_⟩
    have hR : Orientation.map ι (lineReflection heΛ hee) o₀ = -o₀ :=
      (Orientation.map_eq_neg_iff_det_neg o₀ _ hι).2 (det_lineReflection heΛ hee)
    rw [CapPath.flip_endMap, orientation_map_trans, hR, Orientation.map_neg, h]
    exact neg_neg (G := Module.Ray ℝ (Λe [⋀^ι]→ₗ[ℝ] ℝ)) o₁

end Flip


/-- **Orientation-compatible cap paths for orientations given by bases**, including the
zero-dimensional case: for bases `b₀` of `Λs` and `b₁` of `Λe` there is a cap path whose end map sends
the orientation of `b₀` to that of `b₁`. -/
theorem CapPath.exists_map_basis_orientation [FiniteDimensional ℝ V] {Ω : SymplecticForm V}
    {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V} (hJ : Ω.Compatible J)
    (hs : Ω.IsLagrangian Λs) (he : Ω.IsLagrangian Λe) (hT : Disjoint Λs Λe) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b₀ : Basis ι ℝ Λs) (b₁ : Basis ι ℝ Λe) :
    ∃ γ : CapPath Ω J Λs Λe, Orientation.map ι γ.endMap b₀.orientation = b₁.orientation := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨γ⟩ := CapPath.nonempty hJ hs he hT
    refine ⟨γ, ?_⟩
    rw [b₀.orientation_isEmpty, b₁.orientation_isEmpty,
      Orientation.map_positiveOrientation_of_isEmpty]
  · exact CapPath.exists_map_orientation hJ hs he hT (Module.finrank_eq_card_basis b₀).symm _ _

end JainFirst.Unconditional.Polygon.Caps
