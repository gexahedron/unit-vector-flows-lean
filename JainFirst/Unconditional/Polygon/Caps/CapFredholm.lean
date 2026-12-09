module

public import JainFirst.Unconditional.Polygon.Caps.CapBody
public import JainFirst.Unconditional.Polygon.Caps.CapEndModel
public import JainFirst.NativeInterface.PolygonLocalFredholm
public import JainFirst.NativeInterface.PolygonValueRepresentative

/-!
# Fredholmness of a one-ended cap operator (Seidel §11g, (8.15)–(8.18))

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g: the half-plane operator `D_{H,λ}` with
transverse end planes is Fredholm in the weighted spaces of (8.15)–(8.18) once the weight is below
the spectral gap of its end. Here this is proved for the cap operator `capOperator S d F J` on an
arbitrary once-punctured domain `d : Domain 0` by the local-model criterion of the project
(`polygon_isFredholm_of_localModels`):

* the end: the constant model `∂_s + J ∂_t` with planes `c.planes`, invertible at the weight `δ`
  (`hInv`), with read/write maps through an `EndInverse` of the cap end (`exists_capEndModel`);
* the body: finitely many zero-weight transverse models (`exists_capBodyLocalModels`), on the cap
  in the interior and on a refinement with one added puncture along the boundary;
* the value tube needed by the criterion is the trivial one (`V` itself), with the bounded value
  readout of the completion (`exists_polygonValueRepresentative`, `p = 4 > 2`).

`capOperator_isFredholm_of_data`: the cap operator is Fredholm, given the end data, the plane
data and the auxiliary refinement data (an added puncture, a cutoff `η` and a compact body `Kb`).
These auxiliary data are constructed for the literal input and output caps in
`SelectedCapFredholm.lean`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal NNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.PolygonBodyLocalization
  JainFirst.NativeInterface.PolygonEndLocalization JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae
  stripFibreJetField)

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private def joinedModel {ι κ : Type} (X : ι → Type) (Y : κ → Type) : ι ⊕ κ → Type
  | .inl i => X i
  | .inr j => Y j

private instance joinedModelNormedAddCommGroup {ι κ : Type} (X : ι → Type) (Y : κ → Type)
    [∀ i, NormedAddCommGroup (X i)] [∀ j, NormedAddCommGroup (Y j)] :
    (i : ι ⊕ κ) → NormedAddCommGroup (joinedModel X Y i)
  | .inl i => inferInstanceAs (NormedAddCommGroup (X i))
  | .inr j => inferInstanceAs (NormedAddCommGroup (Y j))

private instance joinedModelNormedSpace {ι κ : Type} (X : ι → Type) (Y : κ → Type)
    [∀ i, NormedAddCommGroup (X i)] [∀ j, NormedAddCommGroup (Y j)]
    [∀ i, NormedSpace ℝ (X i)] [∀ j, NormedSpace ℝ (Y j)] :
    (i : ι ⊕ κ) → NormedSpace ℝ (joinedModel X Y i)
  | .inl i => inferInstanceAs (NormedSpace ℝ (X i))
  | .inr j => inferInstanceAs (NormedSpace ℝ (Y j))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The constant symbol `(a, b, c) ↦ b + J c` as an essentially bounded strip coefficient. -/
@[expose] def constStripSymbol (J : V →L[ℝ] V) : Lp ((V × V × V) →L[ℝ] V) ∞ μStrip :=
  (memLp_top_const (capSymbol J)).toLp _

omit [FiniteDimensional ℝ V] in
theorem constStripSymbol_ae (J : V →L[ℝ] V) :
    ∀ᵐ q ∂μStrip, constStripSymbol J q = capSymbol J :=
  (memLp_top_const (capSymbol J)).coeFn_toLp

omit [FiniteDimensional ℝ V] in
/-- The strip jet operator of the constant symbol is the constant principal operator. -/
theorem stripJetOperator_constStripSymbol (J : V →L[ℝ] V) (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) :
    stripJetOperator δ P 4 (constStripSymbol J) = stripConstantPrincipal J δ P 4 := by
  ext1 x
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ P 4 (constStripSymbol J) x, constStripSymbol_ae J,
    stripConstantPrincipal_ae J δ P 4 x] with q h1 h2 h3
  rw [h1, h2, h3, capSymbol_apply]

/-- The trivial value tube of the completion, with its bounded value readout. -/
theorem exists_trivialValueTube {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
    {d : Domain 0} {S : SobolevData} (K : Perturbation (form := form) d) (hS : S.Valid d)
    {δ : ℝ} (hδ : 0 ≤ δ) (hC : CylindricalOnEnds K S δ) (F : Fin 1 → ℂ → Submodule ℝ V) :
    Nonempty (PolygonValueTube (I := 𝓘(ℝ, V)) (M := V) d S F ((4 : ℝ≥0) : ℝ≥0∞)) := by
  obtain ⟨read, hRead⟩ := exists_polygonValueRepresentative K hS hδ hC (p := (4 : ℝ≥0))
    (by norm_num) F
  exact ⟨⟨1, one_pos, read, hRead, fun p ↦ p.2, contDiff_snd.contMDiff.contMDiffOn,
    fun _ ↦ contMDiff_id, fun _ _ ↦ injective_id.injOn,
    fun _ _ _ ↦ ContinuousLinearEquiv.refl ℝ V, fun _ v _ ↦ (mfderiv_id (x := v)).symm⟩⟩

section Main

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {S : SobolevData} {d : Domain 0} {F : Fin 1 → ℂ → Submodule ℝ V}

local notation "out" => decide ((0 : Fin (0 + 1)) = 0)

theorem out_eq_true : decide ((0 : Fin (0 + 1)) = 0) = true := rfl

/-- **The row form of a one-ended cap operator is Fredholm** (Seidel §11g, (8.15)–(8.18)), given
its end data (end chart with an inverse, cylindrical norm data, the constant end model `c` with its
planes on the end and invertibility at the weight), its plane data along the boundary (Lagrangian,
spanned by smooth fields) and the auxiliary data of a refinement (an added puncture, a cutoff `η`
equal to one on `O`, a compact body `Kb ⊆ O` containing every point of depth `< 3`). -/
theorem capRowOperator_isFredholm_of_data
    (K : Perturbation (form := form) d) (G : EndInverse (K.endChart 0))
    (hS : S.Valid d) (hsecond : ∀ z, S.second z = Complex.I * S.first z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hC : CylindricalOnEnds K S δ)
    (c : StripTransverseModel V)
    (hInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hSide : ∀ (b : Bool) (s : ℝ), (s, if b then (1 : ℝ) else 0) ∈ endHalfStrip (out) →
      (K.endChart 0).toFun (s, if b then 1 else 0) ∈ d.side 0)
    (hEndPlanes : ∀ (b : Bool) (s : ℝ), (s, if b then (1 : ℝ) else 0) ∈ endHalfStrip (out) → ∀ v,
      (v ∈ c.planes b s ↔ v ∈ F 0 ((K.endChart 0).toFun (s, if b then 1 else 0))))
    (hLag : ∀ z ∈ d.side 0, c.form.IsLagrangian (F 0 z))
    {m : ℕ} (v : Fin m → ℂ → V) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) d.surface)
    (hvF : ∀ z ∈ d.side 0, Submodule.span ℝ (range fun k ↦ v k z) = F 0 z)
    {d' : Domain 1} (h : DomainRefinement d d' F (refinedPlanes F))
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) {Cη : ℝ}
    (hηC : ∀ z ∈ openDisc, |η z| + ‖fderiv ℝ η z‖ * (‖S.first z‖ + ‖S.second z‖) ≤ Cη)
    (hη0 : ∀ z ∈ d.surface, z ∉ d'.surface → z ∉ tsupport η)
    {O : Set ℂ} (hO : IsOpen O) (hηO : ∀ z ∈ O, η =ᶠ[𝓝 z] fun _ ↦ 1)
    (hOd' : ∀ z ∈ d.surface, z ∈ O → z ∈ d'.surface)
    {Kb : Set ℂ} (hKb : IsCompact Kb) (hKbd : Kb ⊆ d.surface) (hKbO : Kb ⊆ O)
    (hDeep : ∀ z ∈ d.surface, signedStripTailLength (out) (G.toFun z) < 3 → z ∈ Kb) :
    (capRowOperator S d F (c.principal 0)).IsFredholm := by
  classical
  set J := c.principal 0 with hJdef
  have hJ₂ : J * J = -1 := principal_mul_self c
  ------------------------------------------------------------------ end model
  have hCs : ContDiffOn ℝ ∞ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V)
      (Centre.endDeep (out) 0) := contDiffOn_const
  have hTs : ContDiffOn ℝ ∞ (fun _ : Point ↦ J) (Centre.endDeep (out) 0) := contDiffOn_const
  have hTis : ContDiffOn ℝ ∞ (fun _ : Point ↦ -J) (Centre.endDeep (out) 0) := contDiffOn_const
  have hBound : ∀ q ∈ openStrip, 0 < signedStripTailLength (out) q →
      ‖(fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖ +
          ‖fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖ +
        (‖(fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖ +
          ‖fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q‖) +
        (‖(fun _ : Point ↦ J) q‖ + ‖(fun _ : Point ↦ -J) q‖) ≤
      (‖ContinuousLinearMap.id ℝ V‖ + ‖ContinuousLinearMap.id ℝ V‖) + (‖J‖ + ‖-J‖) := by
    intro q _ _
    have h0 : fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) q = 0 := fderiv_const_apply _
    have h1 : ‖(0 : Point →L[ℝ] (V →L[ℝ] V))‖ = 0 := ContinuousLinearMap.opNorm_zero
    rw [h0, h1, add_zero]
  have hTrace : ∀ (b : Bool) (s : ℝ), (s, if b then (1 : ℝ) else 0) ∈ endHalfStrip (out) →
      0 < signedStripTailLength (out) (s, if b then 1 else 0) → ∀ w,
        ((fun _ : Point ↦ ContinuousLinearMap.id ℝ V) (s, if b then 1 else 0) w ∈ c.planes b s ↔
          w ∈ F ((fun _ : Bool ↦ (0 : Fin 1)) b)
            ((K.endChart 0).toFun (s, if b then 1 else 0))) :=
    fun b s hs _ w ↦ hEndPlanes b s hs w
  have hId : ∀ᵐ q ∂μStrip, 0 < signedStripTailLength (out) q → ∀ j,
      constStripSymbol J q (stripFibreJetField (fun _ ↦ ContinuousLinearMap.id ℝ V) q j) =
        (fun _ : Point ↦ J) q (capRowSymbol J j) := by
    filter_upwards [constStripSymbol_ae J] with q hq _ j
    rw [hq, Centre.stripFibreJetField_const, capSymbol_eq_comp hJ₂]
    rfl
  have hModel : (stripJetOperator δ c.planes 4 (constStripSymbol J)).IsInvertible := by
    rw [stripJetOperator_constStripSymbol]
    exact hInv
  obtain ⟨eEnd, rX, wX, rY, wY, hEndIn, hEndOut, hEndX, hEndY⟩ :=
    exists_capEndModel K 0 G hS hC F c.planes (fun _ ↦ 0)
      (fun b s hs ↦ hSide b s hs) le_rfl
      (fun _ ↦ ContinuousLinearMap.id ℝ V) (fun _ ↦ ContinuousLinearMap.id ℝ V)
      (fun _ ↦ J) (fun _ ↦ -J) hCs hCs hTs hTis (fun _ _ w ↦ ⟨rfl, rfl⟩)
      (fun _ _ w ↦ by simp only [neg_apply, apply_apply_of_mul_self hJ₂, neg_neg])
      (by positivity) hBound hTrace hδ (capRowOperator S d F J) (fun _ ↦ capRowSymbol J)
      (capRowOperator_ae J) (constStripSymbol J) hModel hId
      (cutoff := 2) (by norm_num)
  ------------------------------------------------------------------ body
  let χE : ℂ → ℝ := invEndCutoff K 0 G 2
  let β : ℂ → ℝ := fun z ↦ 1 - χE z
  have hΓs : ContDiffOn ℝ ∞ G.toFun d.surface := fun z hz ↦ (G.smooth z hz).contDiffWithinAt
  have hχs : ContDiffOn ℝ ∞ χE d.surface :=
    (contDiff_stripTailModelCutoff (out) 2).comp_contDiffOn hΓs
  have hβ : ContDiffOn ℝ ∞ β d.surface := contDiffOn_const.sub hχs
  have hβK : ∀ z ∈ d.surface, β z ≠ 0 → z ∈ Kb := by
    intro z hz hb
    apply hDeep z hz
    by_contra hge
    have hge' : 3 ≤ signedStripTailLength (out) (G.toFun z) := le_of_not_gt hge
    apply hb
    change 1 - stripTailModelCutoff (out) 2 (G.toFun z) = 0
    rw [stripTailModelCutoff, Real.smoothTransition.one_of_one_le (by linarith [hge']), sub_self]
  obtain ⟨ι, _, cj, e, RX, LX, RY, LY, ρ, h1, h2, h3, h4, hsum⟩ :=
    exists_capBodyLocalModels c hS hsecond h hLag v hv hvF hη hηC hη0 hO hηO hOd' hKb hKbd hKbO
      hβ hβK
  obtain ⟨T⟩ := exists_trivialValueTube (V := V) K hS hδ hC F
  ------------------------------------------------------------------ assembly
  let Ix := Unit ⊕ ι
  let Xlocal : Ix → Type :=
    joinedModel (fun _ : Unit ↦ StripW1p δ c.planes 4) (fun j ↦ StripW1p 0 (cj j).planes 4)
  let Ylocal : Ix → Type := joinedModel (fun _ : Unit ↦ StripLp (E := V) 4) (fun _ : ι ↦ Lp V 4 μStrip)
  let _ : (i : Ix) → NormedAddCommGroup (Xlocal i) :=
    joinedModelNormedAddCommGroup (fun _ : Unit ↦ StripW1p δ c.planes 4)
      (fun j ↦ StripW1p 0 (cj j).planes 4)
  let _ : (i : Ix) → NormedSpace ℝ (Xlocal i) :=
    joinedModelNormedSpace (fun _ : Unit ↦ StripW1p δ c.planes 4)
      (fun j ↦ StripW1p 0 (cj j).planes 4)
  let _ : (i : Ix) → NormedAddCommGroup (Ylocal i) :=
    joinedModelNormedAddCommGroup (fun _ : Unit ↦ StripLp (E := V) 4) (fun _ : ι ↦ Lp V 4 μStrip)
  let _ : (i : Ix) → NormedSpace ℝ (Ylocal i) :=
    joinedModelNormedSpace (fun _ : Unit ↦ StripLp (E := V) 4) (fun _ : ι ↦ Lp V 4 μStrip)
  let eAll : ∀ i, Xlocal i ≃L[ℝ] Ylocal i := fun i ↦
    match i with | .inl _ => eEnd | .inr j => e j
  let rX' : ∀ i, PolygonW1p S d F 4 →L[ℝ] Xlocal i := fun i ↦
    match i with | .inl _ => rX | .inr j => RX j
  let lX' : ∀ i, Xlocal i →L[ℝ] PolygonW1p S d F 4 := fun i ↦
    match i with | .inl _ => wX | .inr j => LX j
  let rY' : ∀ i, PolygonLp (V := V) S 4 →L[ℝ] Ylocal i := fun i ↦
    match i with | .inl _ => rY | .inr j => RY j
  let lY' : ∀ i, Ylocal i →L[ℝ] PolygonLp (V := V) S 4 := fun i ↦
    match i with | .inl _ => wY | .inr j => LY j
  let weights : Ix → ℂ → ℝ := Sum.elim (fun _ ↦ χE) ρ
  apply polygon_isFredholm_of_localModels T hS (capRowOperator S d F J) eAll rX' lX' rY' lY' weights
  · intro i x
    cases i with
    | inl _ => exact hEndX x
    | inr j => exact h3 j x
  · intro i y
    cases i with
    | inl _ => exact hEndY y
    | inr j => exact h4 j y
  · filter_upwards [ae_mem_polygonOpenDisc S] with z hz
    have hzs := DiscBoundaryExpansion.openDisc_subset_surface d hz
    change (∑ i : Unit ⊕ ι, Sum.elim (fun _ ↦ χE) ρ i z) = 1
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    rw [hsum z hzs]
    simp only [β]
    ring
  · intro i
    cases i with
    | inl _ => exact hEndIn
    | inr j => exact h1 j
  · intro i
    cases i with
    | inl _ => exact hEndOut
    | inr j => exact h2 j

/-- **A one-ended cap operator is Fredholm** (Seidel §11g, (8.15)–(8.18)), under the data of
`capRowOperator_isFredholm_of_data`. -/
theorem capOperator_isFredholm_of_data
    (K : Perturbation (form := form) d) (G : EndInverse (K.endChart 0))
    (hS : S.Valid d) (hsecond : ∀ z, S.second z = Complex.I * S.first z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hC : CylindricalOnEnds K S δ)
    (c : StripTransverseModel V)
    (hInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hSide : ∀ (b : Bool) (s : ℝ), (s, if b then (1 : ℝ) else 0) ∈ endHalfStrip (out) →
      (K.endChart 0).toFun (s, if b then 1 else 0) ∈ d.side 0)
    (hEndPlanes : ∀ (b : Bool) (s : ℝ), (s, if b then (1 : ℝ) else 0) ∈ endHalfStrip (out) → ∀ v,
      (v ∈ c.planes b s ↔ v ∈ F 0 ((K.endChart 0).toFun (s, if b then 1 else 0))))
    (hLag : ∀ z ∈ d.side 0, c.form.IsLagrangian (F 0 z))
    {m : ℕ} (v : Fin m → ℂ → V) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) d.surface)
    (hvF : ∀ z ∈ d.side 0, Submodule.span ℝ (range fun k ↦ v k z) = F 0 z)
    {d' : Domain 1} (h : DomainRefinement d d' F (refinedPlanes F))
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) {Cη : ℝ}
    (hηC : ∀ z ∈ openDisc, |η z| + ‖fderiv ℝ η z‖ * (‖S.first z‖ + ‖S.second z‖) ≤ Cη)
    (hη0 : ∀ z ∈ d.surface, z ∉ d'.surface → z ∉ tsupport η)
    {O : Set ℂ} (hO : IsOpen O) (hηO : ∀ z ∈ O, η =ᶠ[𝓝 z] fun _ ↦ 1)
    (hOd' : ∀ z ∈ d.surface, z ∈ O → z ∈ d'.surface)
    {Kb : Set ℂ} (hKb : IsCompact Kb) (hKbd : Kb ⊆ d.surface) (hKbO : Kb ⊆ O)
    (hDeep : ∀ z ∈ d.surface, signedStripTailLength (out) (G.toFun z) < 3 → z ∈ Kb) :
    (capOperator S d F (c.principal 0)).IsFredholm :=
  capOperator_isFredholm_of_row (principal_mul_self c)
    (capRowOperator_isFredholm_of_data K G hS hsecond hδ hC c hInv hSide hEndPlanes hLag v hv hvF h
      hη hηC hη0 hO hηO hOd' hKb hKbd hKbO hDeep)

end Main

end JainFirst.Unconditional.Polygon.Caps
