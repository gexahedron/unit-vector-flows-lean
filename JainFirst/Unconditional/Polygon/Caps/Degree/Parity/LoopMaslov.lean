module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.LoopFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.MaslovFrames

/-!
# Parity of the Maslov index of the glued loop of GZ (node `cap-degree`, step C1)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g (the orientation of a loop of Lagrangian planes and the
parity of its Maslov index, used in the proof of Lemma 11.11 and in (11.39)); McDuff–Salamon, Appendix C.3. Let `Λ` be
ANY loop of totally real subspaces of `Fin rk → ℂ` whose circle family is the glued family of `GZIdentity`,
`circlePlanes Λ z = (gzPlanes R γi γo σ₀ σ₁ L L' z).map A`, with `A` complex-linear for `J` (`A ∘ J = i • A`). Read
counterclockwise from the output puncture `ζ₀`, the loop runs through `σ₀` forward, `γi` forward, `σ₁` BACKWARD and `γo`
forward (`LoopFrames.lean`), so a frame of it returns with the orientation return map

  `gzReturn = γo.endMap ∘ σ₁.endMap⁻¹ ∘ γi.endMap ∘ σ₀.endMap : Λ₀ ≃ Λ₀`.

* **`gzLoop_maslovIndex_even_iff_det`**: `Even μ(Λ) ↔ 0 < det (gzReturn)` (both directions);
* `gzLoop_maslovIndex_odd_iff_det`: `Odd μ(Λ) ↔ det (gzReturn) < 0`;
* **`gzLoop_maslovIndex_even_iff_orientation`**: `Even μ(Λ) ↔ gzReturn` maps an (any) orientation of `Λ₀` to itself;
* **`gzLoop_maslovIndex_even_iff_of_orientations`**: if `σ₀`, `γi`, `σ₁` carry the orientations `o₀ ↦ o₀'`, `o₀' ↦ o₁'`,
  `o₁ ↦ o₁'`, then `Even μ(Λ) ↔ γo` carries `o₁ ↦ o₀`.

The rank `rk = 0` is included (all determinants and orientations are trivial there, and `μ = 0`).
The frame of the loop is `A ∘ gzFrame t ∘ A⁻¹` from the base point `ζ₀` (`gzCFrame`); it is also used for the value of
the base loop (`BasePath.lean`).
-/

public noncomputable section

open Complex Function Module Set TauCeti JainFirst.DiscSobolev
open scoped unitInterval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

section Conj

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : AlmostComplexStructure V} {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ))

/-- `A ∘ T ∘ A⁻¹`. -/
@[expose] def conjReal (T : V →L[ℝ] V) : (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ) :=
  (A : V →L[ℝ] (Fin rk → ℂ)) ∘L T ∘L (A.symm : (Fin rk → ℂ) →L[ℝ] V)

theorem conjReal_apply (T : V →L[ℝ] V) (x : Fin rk → ℂ) : conjReal A T x = A (T (A.symm x)) := rfl

theorem conjReal_injective {T : V →L[ℝ] V} (hT : Function.Injective T) : Function.Injective (conjReal A T) :=
  fun _ _ h ↦ A.symm.injective (hT (A.injective h))

theorem conjReal_comp (S T : V →L[ℝ] V) : conjReal A (S ∘L T) = conjReal A S ∘L conjReal A T := by
  ext x
  simp [conjReal_apply]

theorem map_conjReal (T : V →L[ℝ] V) (p : Submodule ℝ V) :
    (p.map (A : V →ₗ[ℝ] (Fin rk → ℂ))).map (conjReal A T : (Fin rk → ℂ) →ₗ[ℝ] (Fin rk → ℂ)) =
      (p.map (T : V →ₗ[ℝ] V)).map (A : V →ₗ[ℝ] (Fin rk → ℂ)) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext v
  simp [conjReal_apply]

variable [FiniteDimensional ℝ V]

theorem symm_I_smul (hA : ∀ v, A (capJ J v) = Complex.I • A v) (x : Fin rk → ℂ) :
    A.symm (Complex.I • x) = J (A.symm x) := by
  apply A.injective
  rw [A.apply_symm_apply]
  have h := hA (A.symm x)
  rw [A.apply_symm_apply] at h
  exact h.symm

theorem conjReal_commute (hA : ∀ v, A (capJ J v) = Complex.I • A v) {T : V →L[ℝ] V} (hT : JComm J T)
    (x : Fin rk → ℂ) : conjReal A T (Complex.I • x) = Complex.I • conjReal A T x := by
  rw [conjReal_apply, conjReal_apply, symm_I_smul A hA, hT (A.symm x), ← hA]
  rfl

end Conj

section Loop

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
  (γi : CapPath Ω J Λ₀' Λ₁') (γo : CapPath Ω J Λ₁ Λ₀) (σ₀ : CapPath Ω J Λ₀ Λ₀')
  (σ₁ : CapPath Ω J Λ₁ Λ₁') (L L' : ℝ) {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ))
  (hA : ∀ v, A (capJ J v) = Complex.I • A v)

/-- **The orientation return map of the glued loop**: `γo.endMap ∘ σ₁.endMap⁻¹ ∘ γi.endMap ∘ σ₀.endMap`. -/
@[expose] def gzReturn : Λ₀ ≃ₗ[ℝ] Λ₀ :=
  σ₀.endMap.trans (γi.endMap.trans (σ₁.endMap.symm.trans γo.endMap))

/-- **The complex frame of the glued loop** from the base point `ζ₀`: `A ∘ gzFrame t ∘ A⁻¹`. -/
@[expose] def gzCFrame (t : I) : (Fin rk → ℂ) ≃L[ℂ] (Fin rk → ℂ) :=
  complexEquivOfCommute (conjReal A (gzFrame R γi γo σ₀ σ₁ L L' t) : (Fin rk → ℂ) →ₗ[ℝ] (Fin rk → ℂ))
    (conjReal_commute A hA (gzFrame_complexLinear R γi γo σ₀ σ₁ L L' t))
    (conjReal_injective A (gzFrame_injective R γi γo σ₀ σ₁ L L' t))

theorem gzCFrame_restrictScalars (t : I) :
    (((gzCFrame R γi γo σ₀ σ₁ L L' A hA t).toLinearEquiv :
        (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)).restrictScalars ℝ) =
      (conjReal A (gzFrame R γi γo σ₀ σ₁ L L' t) : (Fin rk → ℂ) →ₗ[ℝ] (Fin rk → ℂ)) := rfl

theorem gzCFrame_apply (t : I) (x : Fin rk → ℂ) :
    gzCFrame R γi γo σ₀ σ₁ L L' A hA t x = A (gzFrame R γi γo σ₀ σ₁ L L' t (A.symm x)) := rfl

theorem continuous_gzCFrame :
    Continuous fun t ↦ (gzCFrame R γi γo σ₀ σ₁ L L' A hA t : (Fin rk → ℂ) →L[ℂ] (Fin rk → ℂ)) :=
  continuous_complexEquivOfCommute (fun t : I ↦ conjReal A (gzFrame R γi γo σ₀ σ₁ L L' t))
    (continuous_const.clm_comp (((continuous_gzFrame R γi γo σ₀ σ₁ L L').comp
      continuous_subtype_val).clm_comp continuous_const)) _ _

/-- The monodromy `A ∘ gzMono ∘ A⁻¹` as a complex-linear map. -/
@[expose] def gzCMono : (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ) :=
  complexOfCommute (conjReal A (gzMono γi γo σ₀ σ₁) : (Fin rk → ℂ) →ₗ[ℝ] (Fin rk → ℂ))
    (conjReal_commute A hA (gzMono_complexLinear γi γo σ₀ σ₁))

variable {R γi γo σ₀ σ₁ L L'}

/-- **The glued loop read from `ζ₀` is moved by the complex frame** from `L₀ = A Λ₁`. -/
theorem circlePlanes_gzCFrame (hL : 2 ≤ L) (hL' : 2 ≤ L') (Λ : TotallyRealLoop (Fin rk → ℂ))
    (hΛ : ∀ z : Circle, circlePlanes Λ z =
      (gzPlanes R γi γo σ₀ σ₁ L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) (t : I) :
    circlePlanes Λ (outputPoint d * unitToCircle t) =
      (Λ₁.map (A : V →ₗ[ℝ] (Fin rk → ℂ))).map
        (((gzCFrame R γi γo σ₀ σ₁ L L' A hA t).toLinearEquiv :
          (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)).restrictScalars ℝ) := by
  rw [gzCFrame_restrictScalars, map_conjReal, map_gzFrame hL hL' ⟨t.2.1, t.2.2⟩, hΛ,
    unitToCircle_apply]

omit [FiniteDimensional ℝ V] in
theorem gzMono_mem {v : V} (hv : v ∈ Λ₁) : gzMono γi γo σ₀ σ₁ v ∈ Λ₁ := by
  have h := Submodule.mem_map_of_mem (f := (gzMono γi γo σ₀ σ₁ : V →ₗ[ℝ] V)) hv
  rw [map_gzMono] at h
  exact h

theorem gzCMono_mem {x : Fin rk → ℂ} (hx : x ∈ Λ₁.map (A : V →ₗ[ℝ] (Fin rk → ℂ))) :
    gzCMono γi γo σ₀ σ₁ A hA x ∈ Λ₁.map (A : V →ₗ[ℝ] (Fin rk → ℂ)) := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨gzMono γi γo σ₀ σ₁ v, gzMono_mem hv, ?_⟩
  · change A (gzMono γi γo σ₀ σ₁ v) = A (gzMono γi γo σ₀ σ₁ (A.symm (A v)))
    rw [A.symm_apply_apply]

theorem gzCFrame_one (hL : 2 ≤ L) (hL' : 2 ≤ L') :
    ((gzCFrame R γi γo σ₀ σ₁ L L' A hA 1).toLinearEquiv : (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
      ((gzCFrame R γi γo σ₀ σ₁ L L' A hA 0).toLinearEquiv : (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) ∘ₗ
        gzCMono γi γo σ₀ σ₁ A hA := by
  refine LinearMap.ext fun x ↦ ?_
  change A (gzFrame R γi γo σ₀ σ₁ L L' ((1 : I) : ℝ) (A.symm x)) =
    A (gzFrame R γi γo σ₀ σ₁ L L' ((0 : I) : ℝ) (A.symm (A (gzMono γi γo σ₀ σ₁ (A.symm x)))))
  rw [A.symm_apply_apply, Set.Icc.coe_one, Set.Icc.coe_zero, gzFrame_one hL hL']
  rfl

variable (γi γo σ₀ σ₁) in
/-- The determinant of the complex monodromy on `L₀ = A Λ₁` is that of the orientation return map. -/
theorem det_gzCMono_restrict
    (hP : ∀ x ∈ Λ₁.map (A : V →ₗ[ℝ] (Fin rk → ℂ)),
      gzCMono γi γo σ₀ σ₁ A hA x ∈ Λ₁.map (A : V →ₗ[ℝ] (Fin rk → ℂ))) :
    LinearMap.det (((gzCMono γi γo σ₀ σ₁ A hA).restrictScalars ℝ).restrict
      hP) = LinearMap.det (gzReturn γi γo σ₀ σ₁ : Λ₀ →ₗ[ℝ] Λ₀) := by
  have hM : ∀ v ∈ Λ₁, gzMono γi γo σ₀ σ₁ v ∈ Λ₁ := fun v hv ↦ gzMono_mem hv
  set M₁ : Λ₁ →ₗ[ℝ] Λ₁ := (gzMono γi γo σ₀ σ₁ : V →ₗ[ℝ] V).restrict hM with hM₁
  let eA : Λ₁ ≃ₗ[ℝ] Λ₁.map (A : V →ₗ[ℝ] (Fin rk → ℂ)) :=
    Submodule.equivMapOfInjective (A : V →ₗ[ℝ] (Fin rk → ℂ)) A.injective Λ₁
  have h1 : ((gzCMono γi γo σ₀ σ₁ A hA).restrictScalars ℝ).restrict hP =
      (eA : Λ₁ →ₗ[ℝ] _) ∘ₗ M₁ ∘ₗ (eA.symm : _ →ₗ[ℝ] Λ₁) := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := eA.surjective y
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change A (gzMono γi γo σ₀ σ₁ (A.symm (A v))) = A (gzMono γi γo σ₀ σ₁ v)
    rw [A.symm_apply_apply]
  let e : Λ₀ ≃ₗ[ℝ] Λ₁ := γo.endMap.symm
  have h2 : M₁ = (e : Λ₀ →ₗ[ℝ] Λ₁) ∘ₗ (gzReturn γi γo σ₀ σ₁ : Λ₀ →ₗ[ℝ] Λ₀) ∘ₗ (e.symm : Λ₁ →ₗ[ℝ] Λ₀) := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    simp only [hM₁, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, e, gzReturn,
      LinearEquiv.symm_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearMap.restrict_apply]
    rw [capPath_endMap_symm_apply, CapPath.endMap_apply, CapPath.endMap_apply, CapPath.endMap_apply]
    rfl
  rw [h1, LinearMap.det_conj, h2, LinearMap.det_conj]

include hA in
/-- **Parity of the Maslov index of the glued loop, determinant form** (both directions): for ANY loop `Λ` with the
circle family of `GZIdentity`, `μ(Λ)` is even iff the orientation return map `γo ∘ σ₁⁻¹ ∘ γi ∘ σ₀` of `Λ₀` has positive
determinant. -/
theorem gzLoop_maslovIndex_even_iff_det (hL : 3 ≤ L) (hL' : 3 ≤ L') (Λ : TotallyRealLoop (Fin rk → ℂ))
    (hΛ : ∀ z : Circle, circlePlanes Λ z =
      (gzPlanes R γi γo σ₀ σ₁ L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) :
    Even Λ.maslovIndex ↔ 0 < LinearMap.det (gzReturn γi γo σ₀ σ₁ : Λ₀ →ₗ[ℝ] Λ₀) := by
  have hL2 : 2 ≤ L := by linarith
  have hL2' : 2 ≤ L' := by linarith
  have hP : ∀ x ∈ Λ₁.map (A : V →ₗ[ℝ] (Fin rk → ℂ)),
      gzCMono γi γo σ₀ σ₁ A hA x ∈ Λ₁.map (A : V →ₗ[ℝ] (Fin rk → ℂ)) :=
    fun x hx ↦ gzCMono_mem A hA hx
  rw [← det_gzCMono_restrict γi γo σ₀ σ₁ A hA hP]
  exact maslovIndex_even_iff_of_rotatedFrame Λ (outputPoint d) (gzCFrame R γi γo σ₀ σ₁ L L' A hA)
    (continuous_gzCFrame R γi γo σ₀ σ₁ L L' A hA) (circlePlanes_gzCFrame A hA hL2 hL2' Λ hΛ) _ hP
    (gzCFrame_one A hA hL2 hL2')

include hA in
/-- **Odd form**: `μ(Λ)` is odd iff the orientation return map has negative determinant. -/
theorem gzLoop_maslovIndex_odd_iff_det (hL : 3 ≤ L) (hL' : 3 ≤ L') (Λ : TotallyRealLoop (Fin rk → ℂ))
    (hΛ : ∀ z : Circle, circlePlanes Λ z =
      (gzPlanes R γi γo σ₀ σ₁ L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) :
    Odd Λ.maslovIndex ↔ LinearMap.det (gzReturn γi γo σ₀ σ₁ : Λ₀ →ₗ[ℝ] Λ₀) < 0 := by
  rw [← Int.not_even_iff_odd, gzLoop_maslovIndex_even_iff_det (A := A) (hA := hA) hL hL' Λ hΛ, not_lt]
  have h0 : LinearMap.det (gzReturn γi γo σ₀ σ₁ : Λ₀ →ₗ[ℝ] Λ₀) ≠ 0 :=
    (gzReturn γi γo σ₀ σ₁).isUnit_det'.ne_zero
  exact ⟨fun h ↦ lt_of_le_of_ne h h0, le_of_lt⟩

include hA in
/-- **Parity of the Maslov index of the glued loop, orientation form**: `μ(Λ)` is even iff the orientation return map
preserves an (any) orientation of `Λ₀` (`Fintype.card ι = dim Λ₀`; for `rk = 0` both sides hold). -/
theorem gzLoop_maslovIndex_even_iff_orientation (hL : 3 ≤ L) (hL' : 3 ≤ L')
    (Λ : TotallyRealLoop (Fin rk → ℂ))
    (hΛ : ∀ z : Circle, circlePlanes Λ z =
      (gzPlanes R γi γo σ₀ σ₁ L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ)))
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℝ Λ₀) (o : Orientation ℝ Λ₀ ι) :
    Even Λ.maslovIndex ↔ Orientation.map ι (gzReturn γi γo σ₀ σ₁) o = o := by
  rw [gzLoop_maslovIndex_even_iff_det (A := A) (hA := hA) hL hL' Λ hΛ,
    Orientation.map_eq_iff_det_pos o _ hι]

include hA in
/-- **Parity of the Maslov index of the glued loop from the orientations carried by the four paths**: if `σ₀`, `γi`,
`σ₁` carry `o₀ ↦ o₀'`, `o₀' ↦ o₁'`, `o₁ ↦ o₁'`, then `μ(Λ)` is even iff `γo` carries `o₁ ↦ o₀`. -/
theorem gzLoop_maslovIndex_even_iff_of_orientations (hL : 3 ≤ L) (hL' : 3 ≤ L')
    (Λ : TotallyRealLoop (Fin rk → ℂ))
    (hΛ : ∀ z : Circle, circlePlanes Λ z =
      (gzPlanes R γi γo σ₀ σ₁ L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ)))
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℝ Λ₀) {o₀ : Orientation ℝ Λ₀ ι}
    {o₀' : Orientation ℝ Λ₀' ι} {o₁ : Orientation ℝ Λ₁ ι} {o₁' : Orientation ℝ Λ₁' ι}
    (h₀ : Orientation.map ι σ₀.endMap o₀ = o₀') (hi : Orientation.map ι γi.endMap o₀' = o₁')
    (h₁ : Orientation.map ι σ₁.endMap o₁ = o₁') :
    Even Λ.maslovIndex ↔ Orientation.map ι γo.endMap o₁ = o₀ := by
  have h₁' : Orientation.map ι σ₁.endMap.symm o₁' = o₁ := by
    rw [← h₁, ← orientation_map_trans, LinearEquiv.self_trans_symm, Orientation.map_refl]
    rfl
  rw [gzLoop_maslovIndex_even_iff_orientation (A := A) (hA := hA) hL hL' Λ hΛ hι o₀, gzReturn,
    orientation_map_trans, h₀, orientation_map_trans, hi, orientation_map_trans, h₁']

end Loop

end JainFirst.Unconditional.Polygon.Caps.Degree
