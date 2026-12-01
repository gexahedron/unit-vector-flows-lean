module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCompact

/-!
# The polygon ↔ strip transplants of the excision and their commutator (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of the linear gluing
formula (11.9), applied to all ends at once as in (12.3); transplant maps as in
`research/agents/gate2_caps/STATE.md` §3.8, §19.6: `a₁₄` reads every end `k` of the polygon with the frame
`sin θ(dep_k) • C_k` (targets: the LITERAL target frame `sin θ • T_k`), `b₄₁` writes every strip back with
`sin θ • Ci_k` (targets: `sin θ • Ti_k`), `θ = excisionAngle (c.ρ k)`.

* `stripA₁₄ M c : M.W →L stripSourceSpace M`, `stripB₄₁ M c`, `stripA₁₄Y M c : PolygonLp Sₕ 4 →L stripTargetSpace M`,
  `stripB₄₁Y M c`, with their almost-everywhere formulas;
* **the strip commutator `(1,4)`** (half of LE-4): `stripCommutator₁₄_ae`: on end `k`,
  `(Q.a₁₄ ∘ D₁ − D₄ ∘ R.a₁₄) x = − 1_{end k} (∂_s sin θ C_k + J_k ∂_t sin θ C_k) (x ∘ e_k).1`, a value term of the
  derivative of the cutoff, supported in `ρ_k ≤ dep_k ≤ ρ_k + 1`, read from the deep identity of
  `selectedDeep_spec` (the constant symbol `capSymbol J_k` beyond `selectedDeepDepth M k + 1`, LITERAL `T_k`);
  `stripCommutator₁₄_isCompact` (Rellich, `exists_compact_stripValue`).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply stripConstantPrincipal
  stripConstantPrincipal_ae)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (c : ExcisionCut M L)

/-! ### The maps -/

include c in
/-- **The `sin θ` cutoff of end `k`** (`θ = excisionAngle (c.ρ k)`), a tail cutoff of the end model. -/
@[expose] def polySinCutoff (k : Fin (n + 1)) : TailCutoff (selectedEndModel M k).start :=
  sinTailCutoff (ρ := c.ρ k) (selectedEndModel M k).start_nonneg (by linarith [c.start_add_four_lt k])

theorem polySinCutoff_χ (k : Fin (n + 1)) : (polySinCutoff M c k).χ = excisionSin (c.ρ k) := rfl

include c in
/-- **`R.a₁₄`**: every end `k` of the polygon read into its strip with the frame `sin θ(dep_k) • C_k`. -/
@[expose] def stripA₁₄ : M.W →L[ℝ] stripSourceSpace M :=
  ContinuousLinearMap.pi fun k ↦ endReadX (selectedEndModel M k)
    (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c k)

include c in
/-- **`R.b₄₁`**: the sum over the ends of the strip written back with the frame `sin θ(dep_k) • Ci_k`. -/
@[expose] def stripB₄₁ : stripSourceSpace M →L[ℝ] M.W :=
  ∑ k : Fin (n + 1), (endWriteX (selectedEndModel M k) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
    (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c k)).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun k : Fin (n + 1) ↦ StripW1p (δ⋆) (selectedEndModel M k).c.planes 4) k)

include c in
/-- **`Q.a₁₄`**: every end `k` of the polygon target read with the LITERAL frame `sin θ(dep_k) • T_k`. -/
@[expose] def stripA₁₄Y : PolygonLp (V := Fibre) (Sₕ) 4 →L[ℝ] stripTargetSpace M :=
  ContinuousLinearMap.pi fun k ↦ endReadY (selectedEndModel M k)
    (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c k)

include c in
/-- **`Q.b₄₁`**: the strip targets written back with the LITERAL frame `sin θ(dep_k) • Ti_k`. -/
@[expose] def stripB₄₁Y : stripTargetSpace M →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4 :=
  ∑ k : Fin (n + 1), (endWriteY (selectedEndModel M k) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
    (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c k)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) k)

/-! ### Almost-everywhere formulas -/

theorem stripA₁₄_apply (v : M.W) (k : Fin (n + 1)) :
    stripA₁₄ M c v k = endReadX (selectedEndModel M k) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
      (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c k) v := rfl

theorem stripA₁₄Y_apply (y : PolygonLp (V := Fibre) (Sₕ) 4) (k : Fin (n + 1)) :
    stripA₁₄Y M c y k = endReadY (selectedEndModel M k) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
      (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c k) y := rfl

include c in
/-- **`R.a₁₄`, a.e. formula** (end `k`): `q ↦ 1_{end k}(q) · jet of (sin θ C_k) applied to x (e_k q)`. -/
theorem stripA₁₄_ae (v : M.W) (k : Fin (n + 1)) :
    ((stripA₁₄ M c v k).val : Point → Jet) =ᵐ[μ] (endInterior k).indicator (fun q ↦
      stripFibreJetField (windowFrame (decide (k = 0)) (excisionSin (c.ρ k)) (selectedEndModel M k).C) q
        (v.val (((Kd).endChart k).toFun q))) :=
  endReadX_ae (selectedEndModel M k) _ _ (polySinCutoff M c k) v

/-- **`Q.a₁₄`, a.e. formula** (end `k`, LITERAL target frame `T_k`). -/
theorem stripA₁₄Y_ae (y : PolygonLp (V := Fibre) (Sₕ) 4) (k : Fin (n + 1)) :
    (stripA₁₄Y M c y k : Point → Fibre) =ᵐ[μ] (endInterior k).indicator (fun q ↦
      windowFrame (decide (k = 0)) (excisionSin (c.ρ k)) (selectedEndModel M k).T q
        (y (((Kd).endChart k).toFun q))) :=
  endReadY_ae (selectedEndModel M k) _ _ (polySinCutoff M c k) y

theorem stripB₄₁_apply (w : stripSourceSpace M) :
    stripB₄₁ M c w = ∑ k : Fin (n + 1), endWriteX (selectedEndModel M k)
      (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
      (polySinCutoff M c k) (w k) := by
  simp only [stripB₄₁, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

theorem stripB₄₁Y_apply (w : stripTargetSpace M) :
    stripB₄₁Y M c w = ∑ k : Fin (n + 1), endWriteY (selectedEndModel M k)
      (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
      (polySinCutoff M c k) (w k) := by
  simp only [stripB₄₁Y, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- **`R.b₄₁`, a.e. formula**: the sum over the ends of the write with `sin θ(dep_k) • Ci_k` through the
affine inverse chart `Γ_k`. -/
theorem stripB₄₁_ae (w : stripSourceSpace M) :
    ((stripB₄₁ M c w).val : ℂ → Jet) =ᵐ[(Sₕ).measure] fun z ↦ ∑ k : Fin (n + 1),
      (endImage ((Kd).endChart k)).indicator (fun z ↦ stripFibreJetField
        (windowFrame (decide (k = 0)) (excisionSin (c.ρ k)) (selectedEndModel M k).Ci)
        ((Rh).chartCoordinate k z) ((w k).val ((Rh).chartCoordinate k z))) z := by
  rw [stripB₄₁_apply, Submodule.coe_sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h := fun k : Fin (n + 1) ↦ endWriteX_ae (selectedEndModel M k)
    (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
    (polySinCutoff M c k) (w k)
  filter_upwards [ae_all_iff.2 h] with z hz
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hz k

/-- **`Q.b₄₁`, a.e. formula** (LITERAL target frames `Ti_k`). -/
theorem stripB₄₁Y_ae (w : stripTargetSpace M) :
    (stripB₄₁Y M c w : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun z ↦ ∑ k : Fin (n + 1),
      (endImage ((Kd).endChart k)).indicator (fun z ↦
        windowFrame (decide (k = 0)) (excisionSin (c.ρ k)) (selectedEndModel M k).Ti
          ((Rh).chartCoordinate k z) (w k ((Rh).chartCoordinate k z))) z := by
  rw [stripB₄₁Y_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h := fun k : Fin (n + 1) ↦ endWriteY_ae (selectedEndModel M k)
    (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
    (polySinCutoff M c k) (w k)
  filter_upwards [ae_all_iff.2 h] with z hz
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hz k

/-! ### The commutator `(1,4)` -/

/-- The value coefficient vanishes where the cutoff is flat. -/
theorem neckValueCoeff_eq_zero_of_fderiv {out : Bool} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (J : Fibre →L[ℝ] Fibre) (A : Point → Fibre →L[ℝ] Fibre) {q : Point}
    (h : fderiv ℝ χ (signedStripTailLength out q) = 0) : neckValueCoeff out χ J A q = 0 := by
  have hd : fderiv ℝ (fun q ↦ χ (signedStripTailLength out q)) q = 0 := by
    have hc := ((hχ.differentiable (by simp)) (signedStripTailLength out q)).hasFDerivAt.comp q
      (((contDiff_signedStripTailLength out).differentiable (by simp)) q).hasFDerivAt
    change fderiv ℝ (χ ∘ signedStripTailLength out) q = 0
    rw [hc.fderiv, h, ContinuousLinearMap.zero_comp]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [neckValueCoeff_apply, hd]
  simp

/-- The value coefficient of the `(1,4)` commutator on end `k`. -/
@[expose] def polyStripValue (k : Fin (n + 1)) : Point → Fibre →L[ℝ] Fibre :=
  fun q ↦ -neckValueCoeff (decide (k = 0)) (excisionSin (c.ρ k))
    ((selectedEndModel M k).c.principal 0) (selectedEndModel M k).C q

/-- **The strip commutator `(1,4)`, a.e. formula** (end `k`): `Q.a₁₄ ∘ D₁ − D₄ ∘ R.a₁₄` is the value term
`− (∂_s sin θ • C_k + J_k (∂_t sin θ • C_k))` of the polygon value read at `e_k q`. The operators agree
exactly on the support: `D₁` is the constant model `capSymbol J_k` in the frames `C_k`, LITERAL `T_k` beyond
`selectedDeepDepth M k + 1` (`selectedDeep_spec`), and `sin θ` is supported beyond `c.ρ k`. -/
theorem stripCommutator₁₄_ae (v : M.W) (k : Fin (n + 1)) :
    ((((stripA₁₄Y M c).comp (selectedDeepOperator M) -
        (stripOperator₄ M).comp (stripA₁₄ M c)) v k : StripLp (E := Fibre) 4) : Point → Fibre)
      =ᵐ[μ] (endInterior k).indicator (fun q ↦
        polyStripValue M c k q (v.val (((Kd).endChart k).toFun q)).1) := by
  set m := selectedEndModel M k with hm
  set out := decide (k = 0) with hout
  set J := m.c.principal 0 with hJdef
  set χ : ℝ → ℝ := excisionSin (c.ρ k) with hχdef
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have hDrow := (selectedDeep_spec M).2.2.1 v
  have hdeep := ((selectedDeep_spec M).2.2.2.2 k).2.1
  have hpull := ae_endInterior_of_ae (Kd) hS hC k hDrow
  change (((stripA₁₄Y M c (selectedDeepOperator M v)) k -
      stripOperator₄ M (stripA₁₄ M c v) k : StripLp (E := Fibre) 4) : Point → Fibre) =ᵐ[μ] _
  rw [stripA₁₄Y_apply, stripOperator₄_apply, stripA₁₄_apply]
  filter_upwards [Lp.coeFn_sub (endReadY m hS hC (polySinCutoff M c k) (selectedDeepOperator M v))
      (stripConstantPrincipal J (δ⋆) m.c.planes 4 (endReadX m hS hC (polySinCutoff M c k) v)),
    endReadY_ae m hS hC (polySinCutoff M c k) (selectedDeepOperator M v),
    stripConstantPrincipal_ae J (δ⋆) m.c.planes 4 (endReadX m hS hC (polySinCutoff M c k) v),
    endReadX_ae m hS hC (polySinCutoff M c k) v, hpull,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q hsub hY hP hX hD hqO
  rw [hsub, Pi.sub_apply, hY, hP, hX]
  by_cases hqI : q ∈ endInterior k
  · rw [indicator_of_mem hqI, indicator_of_mem hqI, indicator_of_mem hqI, hD hqI]
    set j := v.val (((Kd).endChart k).toFun q)
    change windowFrame out χ m.T q (selectedDeepRow M (((Kd).endChart k).toFun q) j) -
      ((stripFibreJetField (windowFrame out χ m.C) q j).2.1 +
        J (stripFibreJetField (windowFrame out χ m.C) q j).2.2) = _
    by_cases hd1 : selectedDeepDepth M k + 1 ≤ signedStripTailLength out q
    · have hstart : m.start < signedStripTailLength out q := by
        linarith [selectedDeep_start_add_four_le M k (le_refl (selectedDeepDepth M k + 1))]
      have hExact : ∀ j', capSymbol J (stripFibreJetField m.C q j') =
          m.T q (selectedDeepRow M (((Kd).endChart k).toFun q) j') := fun j' ↦ by
        rw [← selectedDeepSymbol_eq_capSymbol M k le_rfl q hqO hd1]
        exact hdeep q hqO hstart j'
      have hCd : DifferentiableAt ℝ m.C q :=
        (m.C_smooth.contDiffAt (endDeep_mem_nhds hqO hstart)).differentiableAt (by simp)
      have hχd : DifferentiableAt ℝ (fun q ↦ χ (signedStripTailLength out q)) q :=
        ((contDiff_excisionSin (c.ρ k)).comp (contDiff_signedStripTailLength _)).differentiable
          (by simp) q
      have key := stripJet_scalar_cutoff_commutator
        (fun q ↦ χ (signedStripTailLength out q)) m.C hχd hCd (capSymbol J)
        (selectedDeepRow M (((Kd).endChart k).toFun q)) J 0 (m.T q)
        (fun j' ↦ by rw [capSymbol_apply, zero_apply, add_zero]) hExact j
      rw [capSymbol_apply] at key
      change (stripFibreJetField (windowFrame out χ m.C) q j).2.1 +
          J (stripFibreJetField (windowFrame out χ m.C) q j).2.2 -
        χ (signedStripTailLength out q) • m.T q _ = _ at key
      rw [windowFrame_apply, polyStripValue, neg_apply, neckValueCoeff_apply,
        ← key]
      abel
    · have hlt : signedStripTailLength out q < c.ρ k := by
        linarith [c.deep k]
      have hnot : signedStripTailLength out q ∉ tsupport χ := fun h ↦
        (not_le.2 hlt) (tsupport_excisionSin_subset h)
      have h0 := windowFrame_eventually_zero out m.C hnot
      have hF : stripFibreJetField (windowFrame out χ m.C) q j = 0 := by
        rw [stripFibreJetField_apply, h0.self_of_nhds, h0.fderiv_eq]
        simp
      have hT0 : windowFrame out χ m.T q = 0 := (windowFrame_eventually_zero out m.T hnot).self_of_nhds
      have hflat : fderiv ℝ χ (signedStripTailLength out q) = 0 :=
        fderiv_excisionSin_eq_zero fun h ↦ (not_le.2 hlt) h.1
      rw [hF, hT0, polyStripValue, neckValueCoeff_eq_zero_of_fderiv (contDiff_excisionSin _) J m.C
        hflat]
      simp
  · rw [indicator_of_notMem hqI, indicator_of_notMem hqI, indicator_of_notMem hqI]
    simp

/-- The `(1,4)` value coefficient is continuous on the closed window `ρ − 1/2 ≤ dep ≤ ρ + 3/2`. -/
theorem continuousOn_polyStripValue (k : Fin (n + 1)) :
    ContinuousOn (polyStripValue M c k)
      (neckWindow (decide (k = 0)) (c.ρ k - 1 / 2) (c.ρ k + 3 / 2)) := by
  have hC : ContinuousOn (selectedEndModel M k).C
      (neckWindow (decide (k = 0)) (c.ρ k - 1 / 2) (c.ρ k + 3 / 2)) :=
    (selectedEndModel M k).C_smooth.continuousOn.mono fun q hq ↦
      ⟨show (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q by
        linarith [hq.2.1, c.start_add_four_lt k], hq.1⟩
  exact (continuousOn_neckValueCoeff _ (contDiff_excisionSin _) _ hC).neg

/-- **The strip commutator `(1,4)` is compact** (Rellich through the end read; the coefficient is supported
in the compact window `c.ρ k ≤ dep_k ≤ c.ρ k + 1` of every end). -/
theorem stripCommutator₁₄_isCompact :
    IsCompactOperator ⇑((stripA₁₄Y M c).comp (selectedDeepOperator M) -
      (stripOperator₄ M).comp (stripA₁₄ M c) : M.W →L[ℝ] stripTargetSpace M) := by
  classical
  set K := (stripA₁₄Y M c).comp (selectedDeepOperator M) - (stripOperator₄ M).comp (stripA₁₄ M c)
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have hcomp : ∀ k : Fin (n + 1), IsCompactOperator
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) k).comp K) := by
    intro k
    obtain ⟨Lk, hLk, hLkae⟩ := exists_compact_stripValue (Kd) hS hC k
      (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide)
      (selectedWeight_pos G φ).le (selectedEndModel M k).side (selectedEndModel M k).side_mem
      (a := c.ρ k - 1 / 2) (b := c.ρ k + 3 / 2) (by linarith [c.four_lt k]) (polyStripValue M c k)
      (continuousOn_polyStripValue M c k)
    have heq : (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) k).comp K = Lk := by
      refine ContinuousLinearMap.ext fun v ↦ Lp.ext ?_
      filter_upwards [stripCommutator₁₄_ae M c v k, hLkae v] with q h1 h2
      change (K v k : Point → Fibre) q = _
      rw [h1, h2]
      by_cases hqI : q ∈ endInterior k
      · rw [indicator_of_mem hqI, indicator_of_mem hqI]
        by_cases hqW : q ∈ stripWindow (decide (k = 0)) (c.ρ k - 1 / 2) (c.ρ k + 3 / 2)
        · rw [indicator_of_mem hqW]
        · rw [indicator_of_notMem hqW, zero_apply]
          have hflat : fderiv ℝ (excisionSin (c.ρ k)) (signedStripTailLength (decide (k = 0)) q) = 0 := by
            refine fderiv_excisionSin_eq_zero fun h ↦ hqW ⟨endInterior_subset_openStrip k hqI, ?_, ?_⟩
            · linarith [h.1]
            · linarith [h.2]
          rw [polyStripValue, neckValueCoeff_eq_zero_of_fderiv (contDiff_excisionSin _) _ _ hflat]
          simp
      · rw [indicator_of_notMem hqI, indicator_of_notMem hqI, map_zero]
    rw [heq]
    exact hLk
  have hK : K = ContinuousLinearMap.pi fun k ↦ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) k).comp K := by
    ext1 v
    rfl
  rw [hK]
  exact isCompactOperator_pi _ hcomp

end JainFirst.Unconditional.Polygon.Caps.Excision
