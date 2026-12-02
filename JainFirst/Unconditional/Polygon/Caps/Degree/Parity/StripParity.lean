module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.PairingDegree
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.UnitaryNormalForm
public import JainFirst.Unconditional.Polygon.Caps.Degree.Interface
import all JainFirst.Unconditional.Polygon.Caps.Degree.Interface
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import JainFirst.Native.StripAnalysis.StripUnitaryRealFrames
public import JainFirst.Native.StripAnalysis.StripUnitaryBoundaryPairing
public import JainFirst.Native.StripAnalysis.StripFrameDeterminantComparison
public import JainFirst.Floer.StripEndTopology
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
import all JainFirst.Native.StripAnalysis.StripBoundarySignParity

/-!
# Floer's strip parity for the strip body `Z` (node `cap-degree`, package C, C4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11e–§11g, Lemma 11.9 and the proof of Lemma 11.11: the index
of the strip operator `∂_s + J ∂_t` whose two sides move along Lagrangian paths from the pair `(Λ₀, Λ₁)` at `-∞` to
`(Λ₀', Λ₁')` at `+∞` has the parity of the sum of the two end degrees, where the orientations at `+∞` are those of
`-∞` transported along the two sides:

`(ind Z : ZMod 2) = pairDegree Ω e₀ e₁ + pairDegree Ω (σ₀.endMap e₀) (σ₁.endMap e₁)`.

The proof is Floer's theorem on the native strip (`exists_index_stripEuclidean_of_movingBoundary`) after the unitary
normal form of `(V, Ω, J)` (`exists_unitaryNormalForm`): the two unitary end frames of that theorem are compared with
the transported bases by continuous changes of real frames along the two compactified sides
(`exists_compactified_stripUnitaryRealFrame_of_gauge`, `stripFrameChange`), whose determinants keep their sign, and the
relative imaginary matrices of the end frames are the symplectic pairing matrices
(`map_imaginary_stripUnitaryRelative_eq_symplecticPairing`). This is the argument of the round-graph spatial parity
(`roundGraphSpatial_endDeterminant_mul_pos_iff`) with the cap paths in place of the brane frames.

The hypotheses are generic: both end pairs transverse, both constant end models invertible on an interval
`|ν| < ε` with `δ < ε` (both signs of the weight, as Floer's theorem needs), and `Z` Fredholm at `δ` (in the
application this is the first conclusion of `GZIdentity`).

* `zOperator_index_mod_two_fin`: the statement for bases indexed by `Fin (m + 1)`;
* **`zOperator_index_mod_two`**: the statement for bases indexed by any finite type `ι` with `dim V = 2 |ι|`
  (including `ι` empty).
-/

public noncomputable section

open Complex Filter Function Matrix Module Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] JainFirst.Native.StripAnalysis.complexEuclideanRealInnerProduct

local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "R" n:max => ((Fin n → ℝ))
local notation "tail" d:max => ((ite (d = true) (atTop : Filter ℝ) atBot))
local notation "cap" d:max => (ite (d = true) chordFinish chordStart : ChordInterval)

/-! ### Cap paths, bases and frames -/

section CapPathFacts

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}

/-- Clamping the parameter of a cap path to `[-1, 1]` does not change its frame. -/
theorem capPath_frame_clamp (γ : CapPath Ω J Λs Λe) (s : ℝ) :
    γ.frame (max (-1) (min 1 s)) = γ.frame s := by
  rcases le_total s (-1) with h | h
  · rw [min_eq_right (h.trans (by norm_num)), max_eq_left h, γ.left s h, γ.left (-1) le_rfl]
  · rcases le_total s 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (by norm_num), γ.right s h']

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem basisFrame_single {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Submodule ℝ V} (e : Basis ι ℝ Λ) (i : ι) : basisFrame e (Pi.single i 1) = e i := by
  unfold basisFrame
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equivFun_symm_single, Submodule.subtype_apply]

/-- The end frame of a cap path carries the frame of a basis to the frame of the transported basis. -/
theorem capPath_frame_one_basisFrame {ι : Type*} [Fintype ι] (γ : CapPath Ω J Λs Λe) (e : Basis ι ℝ Λs)
    (x : ι → ℝ) : γ.frame 1 (basisFrame e x) = basisFrame (e.map γ.endMap) x := by
  unfold basisFrame
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equivFun_symm_apply, Basis.map_apply,
    Submodule.subtype_apply, map_sum, map_smul, CapPath.endMap_apply]

end CapPathFacts

/-! ### Reindexing and the empty case -/

section Reindex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- **The pairing degree does not depend on the indexing of the two bases.** -/
theorem pairDegree_reindex (Ω : SymplecticForm V) {Λ₀ Λ₁ : Submodule ℝ V} (e : Basis ι ℝ Λ₀)
    (f : Basis ι ℝ Λ₁) (r : ι ≃ κ) : pairDegree Ω (e.reindex r) (f.reindex r) = pairDegree Ω e f := by
  unfold pairDegree
  congr 1
  have h : symplecticBoundaryPairingMatrix Ω (basisFrame (e.reindex r)) (basisFrame (f.reindex r)) =
      (symplecticBoundaryPairingMatrix Ω (basisFrame e) (basisFrame f)).submatrix r.symm r.symm := by
    ext i j
    simp only [symplecticBoundaryPairingMatrix, Matrix.submatrix_apply, basisFrame_single, Basis.reindex_apply]
  rw [h, Matrix.det_submatrix_equiv_self]

/-- The pairing degree of bases indexed by an empty type is `0` (the empty determinant is `1`). -/
theorem pairDegree_of_isEmpty [IsEmpty ι] (Ω : SymplecticForm V) {Λ₀ Λ₁ : Submodule ℝ V} (e : Basis ι ℝ Λ₀)
    (f : Basis ι ℝ Λ₁) : pairDegree Ω e f = 0 := by
  unfold pairDegree orientedIntersectionDegree
  rw [Matrix.det_isEmpty]
  simp

end Reindex

/-- The strip operator on a zero fibre has index `0` (both completions are zero). -/
theorem stripConstantPrincipal_index_of_subsingleton' {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F]
    (J : F →L[ℝ] F) (δ : ℝ) (P : Bool → ℝ → Submodule ℝ F) :
    (stripConstantPrincipal J δ P 4).index = 0 := by
  apply ContinuousLinearMap.index_eq_zero_of_bijective
  constructor
  · intro x y _
    apply Subtype.ext
    apply MeasureTheory.Lp.ext
    exact Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
  · intro y
    refine ⟨0, ?_⟩
    apply MeasureTheory.Lp.ext
    exact Eventually.of_forall fun _ ↦ Subsingleton.elim _ _

/-! ### The compactified clamp parameter -/

/-- The parameter `[0, 1] → [-1, 1]` of the compactified strip, clamped: `stripParameter s ↦ max (-1) (min 1 s)`. -/
@[expose] def clampParameter (t : ChordInterval) : ℝ :=
  (max ((-1 : ℝ) : EReal) (min ((1 : ℝ) : EReal) (stripParameterHomeomorph.symm t))).toReal

theorem continuous_clampParameter : Continuous clampParameter := by
  have hg : Continuous fun x : EReal ↦ max ((-1 : ℝ) : EReal) (min ((1 : ℝ) : EReal) x) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmem (x : EReal) :
      max ((-1 : ℝ) : EReal) (min ((1 : ℝ) : EReal) x) ∈ ({⊥, ⊤}ᶜ : Set EReal) := by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · exact ne_bot_of_gt (lt_max_of_lt_left (EReal.bot_lt_coe _))
    · exact ne_top_of_lt (max_lt (EReal.coe_lt_top _) (min_lt_of_left_lt (EReal.coe_lt_top _)))
  exact EReal.continuousOn_toReal.comp_continuous (hg.comp stripParameterHomeomorph.symm.continuous)
    fun t ↦ hmem _

theorem clampParameter_stripParameter (s : ℝ) : clampParameter (stripParameter s) = max (-1) (min 1 s) := by
  have h : stripParameterHomeomorph.symm (stripParameter s) = (s : EReal) :=
    stripParameterHomeomorph.symm_apply_eq.mpr (stripParameterHomeomorph_coe s).symm
  unfold clampParameter
  rw [h, ← EReal.coe_strictMono.monotone.map_min, ← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe]

theorem clampParameter_start : clampParameter chordStart = -1 := by
  have h : stripParameterHomeomorph.symm chordStart = ⊥ :=
    stripParameterHomeomorph.symm_apply_eq.mpr stripParameterHomeomorph_bot.symm
  unfold clampParameter
  rw [h, min_eq_right bot_le, max_eq_left bot_le, EReal.toReal_coe]

theorem clampParameter_finish : clampParameter chordFinish = 1 := by
  have h : stripParameterHomeomorph.symm chordFinish = ⊤ :=
    stripParameterHomeomorph.symm_apply_eq.mpr stripParameterHomeomorph_top.symm
  unfold clampParameter
  rw [h, min_eq_left le_top, max_eq_right (EReal.coe_le_coe_iff.mpr (by norm_num)), EReal.toReal_coe]

theorem denseRange_stripParameter' : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩

/-! ### Transport to the unitary normal form -/

section Transport

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-- A Lagrangian plane maps to a Lagrangian plane of the transported form. -/
theorem isLagrangian_map_transport {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (u : V ≃L[ℝ] W) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) :
    (Ω.transport u.toLinearEquiv).IsLagrangian (Λ.map u.toLinearMap) := by
  have hi : (Ω.transport u.toLinearEquiv).IsIsotropic (Λ.map u.toLinearMap) := by
    rw [SymplecticForm.isIsotropic_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [SymplecticForm.transport_apply]
    have hx' : u.toLinearEquiv.symm (u.toLinearMap x) = x := u.toLinearEquiv.symm_apply_apply x
    have hy' : u.toLinearEquiv.symm (u.toLinearMap y) = y := u.toLinearEquiv.symm_apply_apply y
    rw [hx', hy']
    exact SymplecticForm.isIsotropic_iff.mp hΛ.isIsotropic x hx y hy
  refine hi.isLagrangian_of_finrank ?_
  rw [← (Submodule.equivMapOfInjective u.toLinearMap u.injective Λ).finrank_eq, hΛ.two_mul_finrank]
  exact u.toLinearEquiv.finrank_eq

/-- The planes of a cap path, read through a linear isomorphism to `ℂⁿ`, have a smooth orthogonal projection. -/
theorem contDiff_starProjection_capPath {n : ℕ} (u : V ≃L[ℝ] H n) {Λs Λe : Submodule ℝ V}
    (γ : CapPath Ω J Λs Λe) :
    ContDiff ℝ ∞ (fun s ↦ ((γ.plane s).map u.toLinearMap).starProjection) := by
  let b := Module.finBasis ℝ Λs
  let q (s : ℝ) (i : Fin (finrank ℝ Λs)) : H n := u (γ.frame s (b i))
  have hq (i : Fin (finrank ℝ Λs)) : ContDiff ℝ ∞ (fun s ↦ q s i) :=
    (u : V →L[ℝ] H n).contDiff.comp (γ.smooth.clm_apply contDiff_const)
  have hRank (s : ℝ) : finrank ℝ ((γ.plane s).map u.toLinearMap) = finrank ℝ Λs := by
    rw [← (Submodule.equivMapOfInjective u.toLinearMap u.injective _).finrank_eq, CapPath.plane,
      ← (Submodule.equivMapOfInjective _ (γ.frame_injective s) Λs).finrank_eq]
  have hSpan (s : ℝ) : Submodule.span ℝ (range (q s)) = (γ.plane s).map u.toLinearMap := by
    let M := u.toLinearMap ∘ₗ (γ.frame s).toLinearMap ∘ₗ Λs.subtype
    change Submodule.span ℝ (range (M ∘ b)) = _
    rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_comp,
      LinearMap.range_comp, Submodule.range_subtype, CapPath.plane]
  exact contDiff_starProjection_of_spanning _ hRank q hq hSpan

end Transport

/-! ### Floer's strip parity -/

section Strip

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}

omit [FiniteDimensional ℝ V] in
theorem zPlanes_false (σ₀ : CapPath Ω J Λ₀ Λ₀') (σ₁ : CapPath Ω J Λ₁ Λ₁') (s : ℝ) :
    zPlanes σ₀ σ₁ false s = σ₀.plane s := by
  simp [zPlanes]

omit [FiniteDimensional ℝ V] in
theorem zPlanes_true (σ₀ : CapPath Ω J Λ₀ Λ₀') (σ₁ : CapPath Ω J Λ₁ Λ₁') (s : ℝ) :
    zPlanes σ₀ σ₁ true s = σ₁.plane s := by
  simp [zPlanes]

/-- The non-degeneracy of the pairing of two bases of transverse Lagrangian planes. -/
theorem det_pairing_basisFrame_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ Λ' : Submodule ℝ V}
    (hΛ : Ω.IsLagrangian Λ) (hΛ' : Ω.IsLagrangian Λ') (hT : Disjoint Λ Λ') (e : Basis ι ℝ Λ)
    (f : Basis ι ℝ Λ') : (symplecticBoundaryPairingMatrix Ω (basisFrame e) (basisFrame f)).det ≠ 0 := by
  refine det_symplecticBoundaryPairingMatrix_ne_zero Ω _ _ (basisFrame_injective f) ?_ ?_
  · rw [range_basisFrame]
    exact hΛ'.isIsotropic
  · rw [range_basisFrame, range_basisFrame]
    refine (Submodule.isCompl_iff_disjoint Λ Λ' ?_).mpr hT
    have h₁ := hΛ.two_mul_finrank
    have h₂ := hΛ'.two_mul_finrank
    omega

/-- **Floer's strip parity for the strip body** (Seidel Lemma 11.9, proof of Lemma 11.11), bases indexed by
`Fin (m + 1)`: see `zOperator_index_mod_two`. -/
theorem zOperator_index_mod_two_fin (hJ : Ω.Compatible J) {m : ℕ} (hdim : finrank ℝ V = 2 * (m + 1))
    (hT : Disjoint Λ₀ Λ₁) (hT' : Disjoint Λ₀' Λ₁')
    (σ₀ : CapPath Ω J Λ₀ Λ₀') (σ₁ : CapPath Ω J Λ₁ Λ₁') {δ : ℝ} (hδ : 0 ≤ δ)
    (hInv : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J Λ₀ Λ₁ ν).IsInvertible)
    (hInv' : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J Λ₀' Λ₁' ν).IsInvertible)
    (hFred : (zOperator σ₀ σ₁ δ).IsFredholm)
    (e₀ : Basis (Fin (m + 1)) ℝ Λ₀) (e₁ : Basis (Fin (m + 1)) ℝ Λ₁) :
    ((zOperator σ₀ σ₁ δ).index : ZMod 2) =
      pairDegree Ω e₀ e₁ + pairDegree Ω (e₀.map σ₀.endMap) (e₁.map σ₁.endMap) := by
  classical
  obtain ⟨ε₀, hε₀, hI₀⟩ := hInv
  obtain ⟨ε₁, hε₁, hI₁⟩ := hInv'
  -- the unitary normal form
  obtain ⟨u, hJu, hΩu⟩ := exists_unitaryNormalForm hJ hdim
  let σ' : SymplecticForm (H (m + 1)) := Ω.transport u.toLinearEquiv
  have hσ : ∀ x y, (inner ℂ x y).im = σ' x y := fun x y ↦ by
    rw [SymplecticForm.transport_apply, ← hΩu]
    have hx : u (u.toLinearEquiv.symm x) = x := u.toLinearEquiv.apply_symm_apply x
    have hy : u (u.toLinearEquiv.symm y) = y := u.toLinearEquiv.apply_symm_apply y
    rw [hx, hy]
  have hJt : J.transport u.toLinearEquiv = AlmostComplexStructure.ofComplexModule (H (m + 1)) := by
    refine AlmostComplexStructure.ext fun w ↦ ?_
    rw [AlmostComplexStructure.transport_apply, AlmostComplexStructure.ofComplexModule_apply]
    have hw : u (u.toLinearEquiv.symm w) = w := u.toLinearEquiv.apply_symm_apply w
    change u (J (u.toLinearEquiv.symm w)) = I • w
    rw [hJu, hw]
  have hCompat : σ'.Compatible (AlmostComplexStructure.ofComplexModule (H (m + 1))) :=
    hJt ▸ hJ.transport u.toLinearEquiv
  have hE : ∀ v, u (capJ J v) = stripEuclideanPrincipal (m + 1) (u v) := fun v ↦ by
    change u (J v) = (AlmostComplexStructure.ofComplexModule (H (m + 1))) (u v)
    rw [AlmostComplexStructure.ofComplexModule_apply]
    exact hJu v
  -- Lagrangian planes
  have hΛ₀ : Ω.IsLagrangian Λ₀ := σ₀.plane_of_le (-1) le_rfl ▸ σ₀.plane_isLagrangian (-1)
  have hΛ₁ : Ω.IsLagrangian Λ₁ := σ₁.plane_of_le (-1) le_rfl ▸ σ₁.plane_isLagrangian (-1)
  have hΛ₀' : Ω.IsLagrangian Λ₀' := σ₀.plane_of_ge 1 le_rfl ▸ σ₀.plane_isLagrangian 1
  have hΛ₁' : Ω.IsLagrangian Λ₁' := σ₁.plane_of_ge 1 le_rfl ▸ σ₁.plane_isLagrangian 1
  -- the planes in the normal form
  let X : Bool → Bool → Submodule ℝ V := fun d b ↦
    if d then (if b then Λ₁' else Λ₀') else (if b then Λ₁ else Λ₀)
  let P : Bool → ℝ → Submodule ℝ (H (m + 1)) := fun b s ↦ (zPlanes σ₀ σ₁ b s).map u.toLinearMap
  let Q : Bool → Bool → Submodule ℝ (H (m + 1)) := fun d b ↦ (X d b).map u.toLinearMap
  have hXL (d b : Bool) : Ω.IsLagrangian (X d b) := by
    cases d <;> cases b
    exacts [hΛ₀, hΛ₁, hΛ₀', hΛ₁']
  have hZL (b : Bool) (s : ℝ) : Ω.IsLagrangian (zPlanes σ₀ σ₁ b s) := by
    cases b
    exacts [σ₀.plane_isLagrangian s, σ₁.plane_isLagrangian s]
  have hEnd (b d : Bool) (s : ℝ) (hs : if d then 1 ≤ s else s ≤ -1) : zPlanes σ₀ σ₁ b s = X d b := by
    cases d <;> cases b
    · exact σ₀.plane_of_le s hs
    · exact σ₁.plane_of_le s hs
    · exact σ₀.plane_of_ge s hs
    · exact σ₁.plane_of_ge s hs
  have hLag (b : Bool) (s : ℝ) : σ'.IsLagrangian (P b s) := isLagrangian_map_transport u (hZL b s)
  have hQLag (d b : Bool) : σ'.IsLagrangian (Q d b) := isLagrangian_map_transport u (hXL d b)
  have hProj (b : Bool) : ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection) := by
    cases b
    · exact contDiff_starProjection_capPath u σ₀
    · exact contDiff_starProjection_capPath u σ₁
  have hTrans (d : Bool) : Disjoint (Q d false) (Q d true) := by
    refine Submodule.disjoint_map u.injective ?_
    cases d
    exacts [hT, hT']
  have hC1 (b d : Bool) : ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-1 * |s|) := by
    refine ⟨0, le_rfl, ?_⟩
    have hev : ∀ᶠ s in tail d, ∀ᶠ r in 𝓝 s, P b r = Q d b := by
      cases d
      · change ∀ᶠ s in (atBot : Filter ℝ), ∀ᶠ r in 𝓝 s, P b r = Q false b
        filter_upwards [eventually_lt_atBot (-1)] with s hs
        filter_upwards [eventually_lt_nhds hs] with r hr
        exact congrArg (fun K : Submodule ℝ V ↦ K.map u.toLinearMap) (hEnd b false r hr.le)
      · change ∀ᶠ s in (atTop : Filter ℝ), ∀ᶠ r in 𝓝 s, P b r = Q true b
        filter_upwards [eventually_gt_atTop 1] with s hs
        filter_upwards [eventually_gt_nhds hs] with r hr
        exact congrArg (fun K : Submodule ℝ V ↦ K.map u.toLinearMap) (hEnd b true r hr.le)
    filter_upwards [hev] with s hs
    have h1 : P b s = Q d b := hs.self_of_nhds
    have h2 : deriv (fun r ↦ (P b r).starProjection) s = 0 := by
      have hfe : (fun r ↦ (P b r).starProjection) =ᶠ[𝓝 s] fun _ ↦ (Q d b).starProjection :=
        hs.mono fun r hr ↦ by simp only [hr]
      rw [hfe.deriv_eq]
      exact deriv_const _ _
    rw [h2]
    simp only [h1, sub_self, norm_zero, add_zero, zero_mul, le_refl]
  have hPairT (d : Bool) (η : ℝ) : (pairOperator J (X d false) (X d true) η).IsInvertible ↔
      (stripConstantPrincipal (stripEuclideanPrincipal (m + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible := by
    have h := (stripConstantPrincipal_properties_of_constantFibreEquiv u (capJ J)
      (stripEuclideanPrincipal (m + 1)) hE η (fun b _ ↦ X d b) 4).2.2
    have hfun : pairOperator J (X d false) (X d true) η =
        stripConstantPrincipal (capJ J) η (fun b _ ↦ X d b) 4 := by
      unfold pairOperator
      congr 1
      funext b s
      cases b <;> rfl
    rw [hfun]
    exact h
  have hInvH (d : Bool) (η : ℝ) (hη : |η| < min ε₀ ε₁) :
      (stripConstantPrincipal (stripEuclideanPrincipal (m + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible := by
    refine (hPairT d η).mp ?_
    cases d
    · exact hI₀ η (hη.trans_le (min_le_left _ _))
    · exact hI₁ η (hη.trans_le (min_le_right _ _))
  have hF := stripConstantPrincipal_properties_of_constantFibreEquiv u (capJ J)
    (stripEuclideanPrincipal (m + 1)) hE δ (zPlanes σ₀ σ₁) 4
  have hFredH : (stripConstantPrincipal (stripEuclideanPrincipal (m + 1)) δ P 4).IsFredholm := hF.1.mp hFred
  have hIdx : (stripConstantPrincipal (stripEuclideanPrincipal (m + 1)) δ P 4).index =
      (zOperator σ₀ σ₁ δ).index := hF.2.1
  -- Floer's theorem on the native strip
  obtain ⟨A, U₁, W, Rr, N, hR, hN, hA, hAi, hNear, hUs, hUP, hWQ, hUW, -, hParity⟩ :=
    exists_index_stripEuclidean_of_movingBoundary σ' hσ hCompat P Q hLag hQLag hProj hTrans one_pos hC1 hδ
      (lt_min hε₀ hε₁) hInvH hFredH
  rw [hIdx] at hParity
  -- the compactified unitary frames
  have hAT (b d : Bool) : Tendsto (fun s : ℝ ↦ A (s, if b then 1 else 0)) (tail d) (𝓝 1) := by
    have hs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ := (Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr one_pos))).const_mul N
    rw [mul_zero] at hρ
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [hρ.eventually (Iio_mem_nhds hr)] with s hs
    rw [dist_eq_norm]
    exact (hNear b s).trans_lt hs
  have hUtail (b d : Bool) : ∀ᶠ s in tail d, U₁ b s = W b d := by
    cases d
    · exact (eventually_le_atBot (-Rr)).mono fun s hs ↦ hUW b false s hs
    · exact (eventually_ge_atTop Rr).mono fun s hs ↦ hUW b true s hs
  choose C hCi hCP hC₀ hC₁ using fun b ↦
    exists_compactified_stripUnitaryRealFrame_of_gauge (P b) (fun d ↦ Q d b)
      (fun s ↦ A (s, if b then 1 else 0)) (hA.comp (contDiff_id.prodMk contDiff_const)) (fun s ↦ hAi _)
      (hAT b) (U₁ b) (hUs b) (hUP b) (W b) (hWQ b) (hUtail b)
  have hC (b d : Bool) : C b (cap d) = stripMatrixRealFrame (W b d : Mat (m + 1)) := by
    cases d
    · exact hC₀ b
    · exact hC₁ b
  -- the frames of the cap paths along the compactified sides
  let B₀ : Bool → (Fin (m + 1) → ℝ) →ₗ[ℝ] V := fun b ↦ if b then basisFrame e₁ else basisFrame e₀
  let fr : Bool → ℝ → V →L[ℝ] V := fun b x ↦ if b then σ₁.frame x else σ₀.frame x
  let C₂ (b : Bool) (t : ChordInterval) : R (m + 1) →L[ℝ] H (m + 1) :=
    (u : V →L[ℝ] H (m + 1)) ∘L fr b (clampParameter t) ∘L (B₀ b).toContinuousLinearMap
  have hfr (b : Bool) : Continuous (fr b) := by
    cases b
    · exact σ₀.smooth.continuous
    · exact σ₁.smooth.continuous
  have hfri (b : Bool) (x : ℝ) : Injective (fr b x) := by
    cases b
    · exact σ₀.frame_injective x
    · exact σ₁.frame_injective x
  have hB₀i (b : Bool) : Injective (B₀ b) := by
    cases b
    · exact basisFrame_injective e₀
    · exact basisFrame_injective e₁
  have hC₂c (b : Bool) : Continuous (C₂ b) :=
    continuous_const.clm_comp (((hfr b).comp continuous_clampParameter).clm_comp continuous_const)
  have hC₂i (b : Bool) (t : ChordInterval) : Injective (C₂ b t) :=
    u.injective.comp ((hfri b _).comp (hB₀i b))
  have hC₂lin (b : Bool) (t : ChordInterval) : (C₂ b t).toLinearMap =
      u.toLinearMap ∘ₗ (fr b (clampParameter t)).toLinearMap ∘ₗ B₀ b := rfl
  have hC₂P (b : Bool) (s : ℝ) : (C₂ b (stripParameter s)).range = P b s := by
    rw [hC₂lin, LinearMap.range_comp, LinearMap.range_comp, clampParameter_stripParameter]
    cases b
    · change ((LinearMap.range (basisFrame e₀)).map (σ₀.frame (max (-1) (min 1 s))).toLinearMap).map
        u.toLinearMap = (σ₀.plane s).map u.toLinearMap
      rw [range_basisFrame, capPath_frame_clamp]
      rfl
    · change ((LinearMap.range (basisFrame e₁)).map (σ₁.frame (max (-1) (min 1 s))).toLinearMap).map
        u.toLinearMap = (σ₁.plane s).map u.toLinearMap
      rw [range_basisFrame, capPath_frame_clamp]
      rfl
  have hRange (b : Bool) (t : ChordInterval) : (C b t).range = (C₂ b t).range :=
    stripFrame_range_eq_of_dense denseRange_stripParameter' (hC₂c b) (C b).continuous (hC₂i b) (hCi b)
      (fun t ht ↦ by obtain ⟨s, rfl⟩ := ht; rw [hCP b s, hC₂P b s]) t
  let M (b : Bool) (t : ChordInterval) := stripFrameChange (C₂ b t) (C b t) (hC₂i b t) (hCi b t) (hRange b t)
  have hMc (b : Bool) : Continuous fun t ↦ LinearMap.det (M b t).toLinearMap :=
    continuous_det_stripFrameChange (hC₂c b) (C b).continuous (hC₂i b) (hCi b) (hRange b)
  have : PreconnectedSpace ChordInterval :=
    Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
  have hMpos (b : Bool) :
      0 < LinearMap.det (M b chordStart).toLinearMap * LinearMap.det (M b chordFinish).toLinearMap :=
    mul_pos_of_continuous_ne_zero (hMc b) (fun t ↦ (LinearEquiv.isUnit_det' (M b t)).ne_zero)
      chordStart chordFinish
  have hCM (b : Bool) (t : ChordInterval) :
      (C b t).toLinearMap = (C₂ b t).toLinearMap ∘ₗ (M b t).toLinearMap :=
    LinearMap.ext fun x ↦ (stripFrameChange_apply (C₂ b t) (C b t) (hC₂i b t) (hCi b t) (hRange b t) x).symm
  -- the end frames of the cap paths
  have hC₂start (b : Bool) : (C₂ b chordStart).toLinearMap = u.toLinearMap ∘ₗ B₀ b := by
    rw [hC₂lin, clampParameter_start]
    have h1 : fr b (-1) = ContinuousLinearMap.id ℝ V := by
      cases b
      · exact σ₀.left (-1) le_rfl
      · exact σ₁.left (-1) le_rfl
    rw [h1]
    rfl
  have hC₂finish₀ : (C₂ false chordFinish).toLinearMap =
      u.toLinearMap ∘ₗ basisFrame (e₀.map σ₀.endMap) := by
    rw [hC₂lin, clampParameter_finish]
    refine LinearMap.ext fun x ↦ ?_
    exact congrArg u (capPath_frame_one_basisFrame σ₀ e₀ x)
  have hC₂finish₁ : (C₂ true chordFinish).toLinearMap =
      u.toLinearMap ∘ₗ basisFrame (e₁.map σ₁.endMap) := by
    rw [hC₂lin, clampParameter_finish]
    refine LinearMap.ext fun x ↦ ?_
    exact congrArg u (capPath_frame_one_basisFrame σ₁ e₁ x)
  -- the end determinants
  let md (d : Bool) := (((W false d)⁻¹ * W true d : U (m + 1)) : Mat (m + 1)).map Complex.im
  have hmd (d : Bool) : md d = symplecticBoundaryPairingMatrix σ' (C false (cap d)).toLinearMap
      (C true (cap d)).toLinearMap := by
    rw [show md d = _ from map_imaginary_stripUnitaryRelative_eq_symplecticPairing σ' hσ (W false d) (W true d)]
    ext i j
    change σ' (stripUnitaryBoundaryColumn (W false d) i) (stripUnitaryBoundaryColumn (W true d) j) =
      σ' (C false (cap d) (Pi.single i 1)) (C true (cap d) (Pi.single j 1))
    rw [hC false d, hC true d, stripMatrixRealFrame_single, stripMatrixRealFrame_single]
  let a := (symplecticBoundaryPairingMatrix Ω (basisFrame e₀) (basisFrame e₁)).det
  let a' := (symplecticBoundaryPairingMatrix Ω (basisFrame (e₀.map σ₀.endMap))
    (basisFrame (e₁.map σ₁.endMap))).det
  have hdet (d : Bool) : (md d).det = LinearMap.det (M false (cap d)).toLinearMap *
      (if d then a' else a) * LinearMap.det (M true (cap d)).toLinearMap := by
    rw [hmd, hCM false, hCM true, det_symplecticBoundaryPairingMatrix_comp]
    congr 2
    cases d
    · change (symplecticBoundaryPairingMatrix σ' (C₂ false chordStart).toLinearMap
        (C₂ true chordStart).toLinearMap).det = a
      rw [hC₂start, hC₂start]
      exact congrArg Matrix.det (symplecticBoundaryPairingMatrix_transport Ω u.toLinearEquiv _ _)
    · change (symplecticBoundaryPairingMatrix σ' (C₂ false chordFinish).toLinearMap
        (C₂ true chordFinish).toLinearMap).det = a'
      rw [hC₂finish₀, hC₂finish₁]
      exact congrArg Matrix.det (symplecticBoundaryPairingMatrix_transport Ω u.toLinearEquiv _ _)
  have hPar : Even (zOperator σ₀ σ₁ δ).index ↔ 0 < a * a' := by
    refine hParity.trans ?_
    change 0 < (md false).det * (md true).det ↔ _
    rw [hdet false, hdet true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos := mul_pos (hMpos false) (hMpos true)
    rw [show LinearMap.det (M false chordStart).toLinearMap * a * LinearMap.det (M true chordStart).toLinearMap *
        (LinearMap.det (M false chordFinish).toLinearMap * a' * LinearMap.det (M true chordFinish).toLinearMap) =
        (LinearMap.det (M false chordStart).toLinearMap * LinearMap.det (M false chordFinish).toLinearMap *
          (LinearMap.det (M true chordStart).toLinearMap * LinearMap.det (M true chordFinish).toLinearMap)) *
          (a * a') by ring]
    exact mul_pos_iff_of_pos_left hpos
  have ha : a ≠ 0 := det_pairing_basisFrame_ne_zero hΛ₀ hΛ₁ hT e₀ e₁
  have ha' : a' ≠ 0 := det_pairing_basisFrame_ne_zero hΛ₀' hΛ₁' hT' _ _
  have h := index_parity_eq_orientedIntersectionDegree_sub ha ha' hPar
  rw [h, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  rfl

/-- **C4: Floer's strip parity for the strip body `Z`** (Seidel, Lemma 11.9 in the proof of Lemma 11.11). Let `Z`
move from the transverse pair `(Λ₀, Λ₁)` at `-∞` to the transverse pair `(Λ₀', Λ₁')` at `+∞` along the cap paths `σ₀`,
`σ₁` (`zOperator σ₀ σ₁ δ`), let both constant end models be invertible on an interval `|ν| < ε` with `δ < ε`, and let
`Z` be Fredholm at `δ ≥ 0`. Then for bases `e₀` of `Λ₀` and `e₁` of `Λ₁` (indexed by `ι`, `dim V = 2 |ι|`), the index of
`Z` has the parity of the degree of the `-∞` end plus the degree of the `+∞` end for the bases transported along the two
sides:
`(ind Z : ZMod 2) = pairDegree Ω e₀ e₁ + pairDegree Ω (σ₀.endMap e₀) (σ₁.endMap e₁)`. -/
theorem zOperator_index_mod_two (hJ : Ω.Compatible J) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hdim : finrank ℝ V = 2 * Fintype.card ι)
    (hT : Disjoint Λ₀ Λ₁) (hT' : Disjoint Λ₀' Λ₁')
    (σ₀ : CapPath Ω J Λ₀ Λ₀') (σ₁ : CapPath Ω J Λ₁ Λ₁') {δ : ℝ} (hδ : 0 ≤ δ)
    (hInv : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J Λ₀ Λ₁ ν).IsInvertible)
    (hInv' : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J Λ₀' Λ₁' ν).IsInvertible)
    (hFred : (zOperator σ₀ σ₁ δ).IsFredholm)
    (e₀ : Basis ι ℝ Λ₀) (e₁ : Basis ι ℝ Λ₁) :
    ((zOperator σ₀ σ₁ δ).index : ZMod 2) =
      pairDegree Ω e₀ e₁ + pairDegree Ω (e₀.map σ₀.endMap) (e₁.map σ₁.endMap) := by
  classical
  rcases Nat.eq_zero_or_eq_succ_pred (Fintype.card ι) with h0 | hm
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have : Subsingleton V := by
      rw [h0, mul_zero] at hdim
      exact Module.finrank_zero_iff.mp hdim
    rw [pairDegree_of_isEmpty, pairDegree_of_isEmpty, add_zero]
    change ((stripConstantPrincipal (capJ J) δ (zPlanes σ₀ σ₁) 4).index : ZMod 2) = 0
    rw [stripConstantPrincipal_index_of_subsingleton', Int.cast_zero]
  · set m := (Fintype.card ι).pred
    let r : ι ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
    have hdim' : finrank ℝ V = 2 * (m + 1) := by rw [hdim, hm]
    have h := zOperator_index_mod_two_fin hJ hdim' hT hT' σ₀ σ₁ hδ hInv hInv' hFred (e₀.reindex r) (e₁.reindex r)
    have hmap₀ : (e₀.reindex r).map σ₀.endMap = (e₀.map σ₀.endMap).reindex r :=
      Basis.eq_of_apply_eq fun i ↦ by simp only [Basis.map_apply, Basis.reindex_apply]
    have hmap₁ : (e₁.reindex r).map σ₁.endMap = (e₁.map σ₁.endMap).reindex r :=
      Basis.eq_of_apply_eq fun i ↦ by simp only [Basis.map_apply, Basis.reindex_apply]
    rw [h, hmap₀, hmap₁, pairDegree_reindex, pairDegree_reindex]

end Strip

end JainFirst.Unconditional.Polygon.Caps.Degree
