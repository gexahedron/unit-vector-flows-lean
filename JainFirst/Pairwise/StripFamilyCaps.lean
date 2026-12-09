module

public import JainFirst.Pairwise.StripNativeCappedClass
import all JainFirst.Floer.StripCore
import all JainFirst.StripCapsSquare
import all JainFirst.StripEnergyClassFinalHomotopy
import all JainFirst.StripCapsChart
import all JainFirst.StripRelativeClass

/-!
# Actual strip caps with a native model for each boundary label

This adapts only the intrinsic smooth-model bookkeeping of the existing
actual radial-cap construction. Every physical map, cutoff, vanishing cap
integral, complete end path and labelled homotopy is the original one.
Centred simultaneous symplectic-linear-label endpoint charts remain genuine
geometric hypotheses; they are not derived for arbitrary zero-H graph ends.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "χ" => Real.smoothTransition
local notation "𝕀" => unitInterval

private theorem familyStripCapsJoin_apply_private {X : Type}
    (u cm cp : ℝ × ℝ → X) (a b : ℝ) (z : ℝ × ℝ) :
    stripCapsJoin u cm cp a b z =
      if z.1 ≤ 1 / 3 then cm (6 * z.1, z.2) else
        if z.1 ≤ 2 / 3 then
          u (a + (b - a) * Real.smoothTransition (6 * z.1 - 5 / 2),
            Real.smoothTransition z.2) else cp (6 * (1 - z.1), z.2) := by
  rfl

theorem familyStripCapsJoin_apply {X : Type}
    (u cm cp : ℝ × ℝ → X) (a b : ℝ) (z : ℝ × ℝ) :
    stripCapsJoin u cm cp a b z =
      if z.1 ≤ 1 / 3 then cm (6 * z.1, z.2) else
        if z.1 ≤ 2 / 3 then
          u (a + (b - a) * Real.smoothTransition (6 * z.1 - 5 / 2),
            Real.smoothTransition z.2) else cp (6 * (1 - z.1), z.2) := by
  exact familyStripCapsJoin_apply_private u cm cp a b z

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F H' : Fin 2 → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, TopologicalSpace (H' j)] {I' : ∀ j, ModelWithCorners ℝ (F j) (H' j)}

section Squares
variable {L : Fin 2 → Set M} [∀ j, ChartedSpace (H' j) (L j)] {xm xp : M}

variable (I I' L xm xp) in
/-- A labelled square that is the restriction of a map of the plane smooth near the unit square,
whose bottom and top edges are restrictions of curves in the labels smooth near the unit
interval. -/
structure SmoothLabelledSquareFamily where
  /-- The underlying labelled square. -/
  toLabelledSquare : LabelledSquare L xm xp
  /-- The map of the plane. -/
  map : ℝ × ℝ → M
  /-- An open set containing the unit square on which the map is smooth. -/
  domain : Set (ℝ × ℝ)
  isOpen_domain : IsOpen domain
  unitSquare_subset : unitSquare ⊆ domain
  contMDiffOn_map : ContMDiffOn P I ∞ map domain
  apply_eq : ∀ p, toLabelledSquare.toContinuousMap p = map (p.1, p.2)
  /-- The bottom edge curve in the first label. -/
  bottomCurve : ℝ → L 0
  /-- An open set containing the unit interval on which the bottom curve is smooth. -/
  bottomDomain : Set ℝ
  isOpen_bottomDomain : IsOpen bottomDomain
  Icc_subset_bottomDomain : Icc 0 1 ⊆ bottomDomain
  contMDiffOn_bottomCurve : ContMDiffOn 𝓘(ℝ, ℝ) (I' 0) ∞ bottomCurve bottomDomain
  bottomCurve_eq :
    ∀ s : unitInterval, (bottomCurve s : M) = toLabelledSquare.toContinuousMap (s, 0)
  /-- The top edge curve in the second label. -/
  topCurve : ℝ → L 1
  /-- An open set containing the unit interval on which the top curve is smooth. -/
  topDomain : Set ℝ
  isOpen_topDomain : IsOpen topDomain
  Icc_subset_topDomain : Icc 0 1 ⊆ topDomain
  contMDiffOn_topCurve : ContMDiffOn 𝓘(ℝ, ℝ) (I' 1) ∞ topCurve topDomain
  topCurve_eq :
    ∀ s : unitInterval, (topCurve s : M) = toLabelledSquare.toContinuousMap (s, 1)


/-- Two smooth caps with labelled boundary curves give an actual smooth labelled square.
All cap assumptions are geometric properties of maps of the plane; the intrinsic smoothness
of the two side curves follows from the smooth embeddings of the labels. -/
def smoothLabelledSquareFamily_of_stripCaps
    (hL : ∀ j, IsSmoothEmbedding (I' j) I ∞ (Subtype.val : L j → M))
    {u cm cp : ℝ × ℝ → M} {a b : ℝ}
    (hu : ContMDiffOn P I ∞ u S) (hm : ContMDiff P I ∞ cm) (hp : ContMDiff P I ∞ cp)
    (hb₀ : ∀ s, u (s, 0) ∈ L 0) (hb₁ : ∀ s, u (s, 1) ∈ L 1)
    (hm₀ : ∀ t, cm (0, t) = xm) (hp₀ : ∀ t, cp (0, t) = xp)
    (hm₁ : ∀ r, 1 ≤ r → ∀ t, cm (r, t) = u (a, Real.smoothTransition t))
    (hp₁ : ∀ r, 1 ≤ r → ∀ t, cp (r, t) = u (b, Real.smoothTransition t))
    (hmb : ∀ r, cm (r, 0) ∈ L 0) (hmt : ∀ r, cm (r, 1) ∈ L 1)
    (hpb : ∀ r, cp (r, 0) ∈ L 0) (hpt : ∀ r, cp (r, 1) ∈ L 1) :
    SmoothLabelledSquareFamily I I' L xm xp := by
  let W := stripCapsJoin u cm cp a b
  have hW : ContMDiff P I ∞ W := contMDiff_stripCapsJoin hu hm hp hm₁ hp₁
  have hbottom (s : ℝ) : W (s, 0) ∈ L 0 := by
    dsimp only [W]
    rw [familyStripCapsJoin_apply]
    split_ifs
    · exact hmb _
    · simpa using hb₀
        (a + (b - a) * Real.smoothTransition (6 * s - 5 / 2))
    · exact hpb _
  have htop (s : ℝ) : W (s, 1) ∈ L 1 := by
    dsimp only [W]
    rw [familyStripCapsJoin_apply]
    split_ifs
    · exact hmt _
    · simpa using hb₁
        (a + (b - a) * Real.smoothTransition (6 * s - 5 / 2))
    · exact hpt _
  let w : LabelledSquare L xm xp :=
    { toContinuousMap := ⟨fun p ↦ W (p.1, p.2),
        hW.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)⟩
      mem_bottom := fun s ↦ hbottom s
      mem_top := fun s ↦ htop s
      apply_left := by
        intro t
        change stripCapsJoin u cm cp a b (0, t) = xm
        rw [familyStripCapsJoin_apply]
        norm_num
        exact hm₀ t
      apply_right := by
        intro t
        change stripCapsJoin u cm cp a b (1, t) = xp
        rw [familyStripCapsJoin_apply]
        norm_num
        exact hp₀ t }
  have hcurve (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ ↦ W (s, t)) :=
    hW.comp (show ContDiff ℝ ∞ (fun s : ℝ ↦ (s, t)) from
      contDiff_id.prodMk contDiff_const).contMDiff
  exact
    { toLabelledSquare := w
      map := W
      domain := univ
      isOpen_domain := isOpen_univ
      unitSquare_subset := subset_univ _
      contMDiffOn_map := hW.contMDiffOn
      apply_eq := fun _ ↦ rfl
      bottomCurve := fun s ↦ ⟨W (s, 0), hbottom s⟩
      bottomDomain := univ
      isOpen_bottomDomain := isOpen_univ
      Icc_subset_bottomDomain := subset_univ _
      contMDiffOn_bottomCurve :=
        (contMDiff_stripCap_labelCurve (hL 0) (hcurve 0) hbottom).contMDiffOn
      bottomCurve_eq := fun _ ↦ rfl
      topCurve := fun s ↦ ⟨W (s, 1), htop s⟩
      topDomain := univ
      isOpen_topDomain := isOpen_univ
      Icc_subset_topDomain := subset_univ _
      contMDiffOn_topCurve :=
        (contMDiff_stripCap_labelCurve (hL 1) (hcurve 1) htop).contMDiffOn
      topCurve_eq := fun _ ↦ rfl }


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ V] in
theorem labelledHomotopic_familyStripCapsJoin_compactStripSquare
    {u : ℝ × ℝ → M} {a b : ℝ}
    (ψm ψp : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {rm rp : ℝ} (hrm : 0 < rm) (hrp : 0 < rp)
    (hxm : xm ∈ ψm.source) (hψm : ψm xm = 0) (hxp : xp ∈ ψp.source) (hψp : ψp xp = 0)
    (hballm : Metric.ball (0 : V) rm ⊆ ψm.target) (hballp : Metric.ball (0 : V) rp ⊆ ψp.target)
    {Qm₀ Qm₁ Qp₀ Qp₁ : Submodule ℝ V}
    (hLm₀ : ψm.toOpenPartialHomeomorph.IsImage (L 0) Qm₀)
    (hLm₁ : ψm.toOpenPartialHomeomorph.IsImage (L 1) Qm₁)
    (hLp₀ : ψp.toOpenPartialHomeomorph.IsImage (L 0) Qp₀)
    (hLp₁ : ψp.toOpenPartialHomeomorph.IsImage (L 1) Qp₁)
    (hum : ∀ s ≤ a, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ ψm.source ∧ ‖ψm (u (s, t))‖ < rm)
    (hup : ∀ s, b ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ ψp.source ∧ ‖ψp (u (s, t))‖ < rp)
    (v : C(EReal × Icc (0 : ℝ) 1, M)) (hvu : ∀ (s : ℝ) t, v (s, t) = u (s, t))
    (hvm : ∀ t, v (⊥, t) = xm) (hvp : ∀ t, v (⊤, t) = xp)
    (hv₀ : ∀ e, v (e, 0) ∈ L 0) (hv₁ : ∀ e, v (e, 1) ∈ L 1)
    (W : SmoothLabelledSquareFamily I I' L xm xp)
    (hW : W.map = stripCapsJoin u (stripChartCap ψm u a) (stripChartCap ψp u b) a b) :
    W.toLabelledSquare.LabelledHomotopic (compactStripSquare v hvm hvp hv₀ hv₁) := by
  set cs := compactStripSquare v hvm hvp hv₀ hv₁
  -- the reparametrization of the infinite coordinate at the end of the homotopy
  let α : C(𝕀, 𝕀) := ⟨fun x ↦ projIcc 0 1 zero_le_one (3 * x - 1),
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)⟩
  have hα₀ : α 0 = 0 := by
    change projIcc 0 1 zero_le_one (3 * 0 - 1) = 0
    exact projIcc_of_le_left _ (by norm_num)
  have hα₁ : α 1 = 1 := by
    change projIcc 0 1 zero_le_one (3 * 1 - 1) = 1
    exact projIcc_of_right_le _ (by norm_num)
  let cs' := cs.reparam α stripCapInterval hα₀ hα₁ stripCapInterval_zero stripCapInterval_one
  -- slices of the compactification beyond the cutoffs
  have hsm (τ : 𝕀) (t : Icc (0 : ℝ) 1) :=
    compact_slice_left hrm hxm hψm hum hvu hvm (left_cutoff_le a τ) t
  have hsp (τ : 𝕀) (t : Icc (0 : ℝ) 1) :=
    compact_slice_right hrp hxp hψp hup hvu hvp (right_cutoff_ge b τ) t
  -- continuity of the three pieces
  have hkm : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦
      v (stripEndParamReal ((1 - p.1) * stripLogistic a), stripCapInterval p.2.2) := by
    fun_prop
  have hkp : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦
      v (stripEndParamReal ((1 - p.1) * stripLogistic b + p.1), stripCapInterval p.2.2) := by
    fun_prop
  have hcm : Continuous (leftPiece ψm v a) := by
    have h₁ : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦ ψm (v (stripEndParamReal
        ((1 - p.1) * stripLogistic a), stripCapInterval p.2.2)) :=
      ψm.contMDiffOn.continuousOn.comp_continuous hkm fun p ↦ (hsm p.1 _).1
    have h₂ : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦ χ (6 * (p.2.1 : ℝ)) • ψm (v (stripEndParamReal
        ((1 - p.1) * stripLogistic a), stripCapInterval p.2.2)) :=
      (Real.smoothTransition.continuous.comp (by fun_prop)).smul h₁
    exact ψm.symm.contMDiffOn.continuousOn.comp_continuous h₂ fun p ↦
      smoothTransition_smul_mem_target ψm hballm (hsm p.1 _).2 _
  have hcp : Continuous (rightPiece ψp v b) := by
    have h₁ : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦ ψp (v (stripEndParamReal
        ((1 - p.1) * stripLogistic b + p.1), stripCapInterval p.2.2)) :=
      ψp.contMDiffOn.continuousOn.comp_continuous hkp fun p ↦ (hsp p.1 _).1
    have h₂ : Continuous fun p : 𝕀 × (𝕀 × 𝕀) ↦ χ (6 * (1 - (p.2.1 : ℝ))) •
        ψp (v (stripEndParamReal ((1 - p.1) * stripLogistic b + p.1),
          stripCapInterval p.2.2)) :=
      (Real.smoothTransition.continuous.comp (by fun_prop)).smul h₁
    exact ψp.symm.contMDiffOn.continuousOn.comp_continuous h₂ fun p ↦
      smoothTransition_smul_mem_target ψp hballp (hsp p.1 _).2 _
  have hcw : Continuous (windowPiece v a b) := by
    have hg : Continuous fun x : ℝ ↦ windowParam a b x := by
      unfold windowParam
      have := Real.smoothTransition.continuous
      fun_prop
    unfold windowPiece
    fun_prop
  -- the two joins
  have hjoin₁ (p : 𝕀 × (𝕀 × 𝕀)) (hp : (p.2.1 : ℝ) = 1 / 3) :
      leftPiece ψm v a p = windowPiece v a b p := by
    have hw : windowParam a b (1 / 3) = a := by
      rw [windowParam, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero,
        add_zero]
    rw [leftPiece, windowPiece, hp, hw, Real.smoothTransition.one_of_one_le (by norm_num),
      one_smul, chart_symm_apply ψm (hsm p.1 _).1]
    ring_nf
  have hjoin₂ (p : 𝕀 × (𝕀 × 𝕀)) (hp : (p.2.1 : ℝ) = 2 / 3) :
      windowPiece v a b p = rightPiece ψp v b p := by
    have hw : windowParam a b (2 / 3) = b := by
      rw [windowParam, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
      ring
    rw [windowPiece, rightPiece, hp, hw, Real.smoothTransition.one_of_one_le
      (by norm_num), one_smul, chart_symm_apply ψp (hsp p.1 _).1]
    ring_nf
  have hcont : Continuous (capsHomotopyFun ψm ψp v a b) := by
    refine Continuous.if_le hcm (Continuous.if_le hcw hcp (by fun_prop) continuous_const
      hjoin₂) (by fun_prop) continuous_const fun p hp ↦ ?_
    have h : (p.2.1 : ℝ) ≤ 2 / 3 := by rw [hp]; norm_num
    simp only [h, ↓reduceIte]
    exact hjoin₁ p hp
  -- the two ends of the homotopy
  have hstart (q : 𝕀 × 𝕀) : capsHomotopyFun ψm ψp v a b (0, q) =
      W.toLabelledSquare.toContinuousMap q := by
    rw [W.apply_eq, hW]
    unfold capsHomotopyFun stripCapsJoin leftPiece windowPiece rightPiece stripChartCap
      stripCapRadial stripCapReparam stripCapSlice stripCapsWindow windowParam
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero,
      stripEndParamReal_stripLogistic, hvu]
    rfl
  have hend (q : 𝕀 × 𝕀) : capsHomotopyFun ψm ψp v a b (1, q) = cs'.toContinuousMap q := by
    change _ = v (stripEndParam (α q.1), stripCapInterval q.2)
    unfold capsHomotopyFun leftPiece windowPiece rightPiece
    simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    split_ifs with h₁ h₂
    · rw [stripEndParamReal_zero, hvm, hψm, smul_zero, symm_zero hxm hψm]
      have : α q.1 = 0 :=
        show projIcc 0 1 zero_le_one (3 * (q.1 : ℝ) - 1) = 0 from
          projIcc_of_le_left _ (by linarith)
      rw [this, stripEndParam_zero, hvm]
    · rfl
    · rw [stripEndParamReal_one, hvp, hψp, smul_zero, symm_zero hxp hψp]
      have : α q.1 = 1 :=
        show projIcc 0 1 zero_le_one (3 * (q.1 : ℝ) - 1) = 1 from
          projIcc_of_right_le _ (by linarith)
      rw [this, stripEndParam_one, hvp]
  let G : W.toLabelledSquare.toContinuousMap.Homotopy cs'.toContinuousMap :=
    { toFun := capsHomotopyFun ψm ψp v a b
      continuous_toFun := hcont
      map_zero_left := hstart
      map_one_left := hend }
  have hG : W.toLabelledSquare.LabelledHomotopic cs' := by
    refine ⟨G, ?_, ?_, ?_, ?_⟩
    · intro τ s
      change capsHomotopyFun ψm ψp v a b (τ, (s, 0)) ∈ L 0
      unfold capsHomotopyFun leftPiece windowPiece rightPiece
      simp only [stripCapInterval_zero]
      split_ifs
      · exact symm_smoothTransition_smul_mem ψm hballm hLm₀ (hsm τ 0).1 (hsm τ 0).2 (hv₀ _) _
      · exact hv₀ _
      · exact symm_smoothTransition_smul_mem ψp hballp hLp₀ (hsp τ 0).1 (hsp τ 0).2 (hv₀ _) _
    · intro τ s
      change capsHomotopyFun ψm ψp v a b (τ, (s, 1)) ∈ L 1
      unfold capsHomotopyFun leftPiece windowPiece rightPiece
      simp only [stripCapInterval_one]
      split_ifs
      · exact symm_smoothTransition_smul_mem ψm hballm hLm₁ (hsm τ 1).1 (hsm τ 1).2 (hv₁ _) _
      · exact hv₁ _
      · exact symm_smoothTransition_smul_mem ψp hballp hLp₁ (hsp τ 1).1 (hsp τ 1).2 (hv₁ _) _
    · intro τ t
      change capsHomotopyFun ψm ψp v a b (τ, (0, t)) = xm
      unfold capsHomotopyFun leftPiece
      simp only [Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 3 by norm_num, ↓reduceIte, mul_zero,
        Real.smoothTransition.zero, zero_smul]
      exact symm_zero hxm hψm
    · intro τ t
      change capsHomotopyFun ψm ψp v a b (τ, (1, t)) = xp
      unfold capsHomotopyFun rightPiece
      simp only [Set.Icc.coe_one, show ¬ (1 : ℝ) ≤ 1 / 3 by norm_num,
        show ¬ (1 : ℝ) ≤ 2 / 3 by norm_num, ↓reduceIte, sub_self, mul_zero,
        Real.smoothTransition.zero, zero_smul]
      exact symm_zero hxp hψp
  exact hG.trans (cs.labelledHomotopic_reparam α stripCapInterval hα₀ hα₁
    stripCapInterval_zero stripCapInterval_one).symm


end Squares

end JainFirst

namespace JainFirst.Floer

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F H' : Fin 2 → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, TopologicalSpace (H' j)] {I' : ∀ j, ModelWithCorners ℝ (F j) (H' j)}
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  [∀ j, ChartedSpace (H' j) (nativeTwoLabels L₀ L₁ j)]
  {input output : HamiltonianChord D L₀ L₁}

/-- Native finite-energy strips with constant ends have actual smooth capped
representatives of their labelled polygon class, with vanishing area error.
The only chart assumptions are centred Darboux coordinates that carry each
boundary label to a linear subspace. -/
theorem Strip.exists_capped_family_representatives (u : Strip D input output)
    (hω : form.IsNondegenerate)
    (hL : ∀ j, IsSmoothEmbedding (I' j) I ∞ (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
    {σMinus σPlus : SymplecticForm V}
    (ψMinus ψPlus : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {xMinus xPlus : M}
    (hxMinus : xMinus ∈ ψMinus.source) (hxPlus : xPlus ∈ ψPlus.source)
    (hcentreMinus : ψMinus xMinus = 0) (hcentrePlus : ψPlus xPlus = 0)
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus)
    {QMinus₀ QMinus₁ QPlus₀ QPlus₁ : Submodule ℝ V}
    (hMinus₀ : ψMinus.toOpenPartialHomeomorph.IsImage L₀ QMinus₀)
    (hMinus₁ : ψMinus.toOpenPartialHomeomorph.IsImage L₁ QMinus₁)
    (hPlus₀ : ψPlus.toOpenPartialHomeomorph.IsImage L₀ QPlus₀)
    (hPlus₁ : ψPlus.toOpenPartialHomeomorph.IsImage L₁ QPlus₁)
    (hformMinus : ∀ y ∈ ψMinus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σMinus (mfderiv I 𝓘(ℝ, V) ψMinus y v) (mfderiv I 𝓘(ℝ, V) ψMinus y w))
    (hformPlus : ∀ y ∈ ψPlus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σPlus (mfderiv I 𝓘(ℝ, V) ψPlus y v) (mfderiv I 𝓘(ℝ, V) ψPlus y w)) :
    ∃ (a b : ℕ → ℝ)
      (W : ℕ → SmoothLabelledSquareFamily I I' (nativeTwoLabels L₀ L₁) xMinus xPlus),
      Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧ (∀ n, a n < b n) ∧
      (∀ n, (W n).map = stripCapsJoin (stripMap u.map)
        (stripChartCap ψMinus (stripMap u.map) (a n))
        (stripChartCap ψPlus (stripMap u.map) (b n)) (a n) (b n)) ∧
      (∀ n, (W n).toLabelledSquare.polygonClass = nativeClassUnrelabel L₀ L₁ u.polygonClass) ∧
      Tendsto (fun n ↦ (∫ z in unitSquare, planeAreaDensity form.val (W n).map z) -
        ∫ z in Icc (a n) (b n) ×ˢ T, stripSymplecticAreaDensity form (stripMap u.map) z)
          atTop (𝓝 0) := by
  obtain ⟨rm, hrm, hballm⟩ := Metric.mem_nhds_iff.mp
    (ψMinus.open_target.mem_nhds (by simpa only [hcentreMinus] using ψMinus.map_source hxMinus))
  obtain ⟨rp, hrp, hballp⟩ := Metric.mem_nhds_iff.mp
    (ψPlus.open_target.mem_nhds (by simpa only [hcentrePlus] using ψPlus.map_source hxPlus))
  obtain ⟨A, hA⟩ := eventually_atBot.mp
    (u.eventually_chart_small_atOutput ψMinus hxMinus hcentreMinus hendMinus (half_pos hrm))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (u.eventually_chart_small_atInput ψPlus hxPlus hcentrePlus hendPlus (half_pos hrp))
  have hum : ∀ s ≤ A, ∀ t ∈ T,
      stripMap u.map (s, t) ∈ ψMinus.source ∧ ‖ψMinus (stripMap u.map (s, t))‖ < rm := by
    intro s hs t ht
    exact ⟨(hA s hs t ht).1, (hA s hs t ht).2.trans_lt (half_lt_self hrm)⟩
  have hup : ∀ s, B ≤ s → ∀ t ∈ T,
      stripMap u.map (s, t) ∈ ψPlus.source ∧ ‖ψPlus (stripMap u.map (s, t))‖ < rp := by
    intro s hs t ht
    exact ⟨(hB s hs t ht).1, (hB s hs t ht).2.trans_lt (half_lt_self hrp)⟩
  obtain ⟨a₀, b₀, ha₀, hb₀, _, hcapm, hcapp⟩ :=
    u.exists_vanishing_end_chartCaps hω ψMinus ψPlus hxMinus hxPlus
      hcentreMinus hcentrePlus hendMinus hendPlus hformMinus hformPlus
  have hregion : ∀ᶠ n in atTop, a₀ n ≤ min A (-1) ∧ max B 1 ≤ b₀ n :=
    (ha₀.eventually (eventually_le_atBot (min A (-1)))).and
      (hb₀.eventually (eventually_ge_atTop (max B 1)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hregion
  let a : ℕ → ℝ := fun n ↦ a₀ (n + N)
  let b : ℕ → ℝ := fun n ↦ b₀ (n + N)
  have haA (n : ℕ) : a n ≤ A :=
    (hN (n + N) (Nat.le_add_left N n)).1.trans (min_le_left _ _)
  have hbB (n : ℕ) : B ≤ b n :=
    (le_max_left _ _).trans (hN (n + N) (Nat.le_add_left N n)).2
  have hab (n : ℕ) : a n < b n := by
    have hm := (hN (n + N) (Nat.le_add_left N n)).1.trans (min_le_right _ _)
    have hp := (le_max_right _ _).trans (hN (n + N) (Nat.le_add_left N n)).2
    change a₀ (n + N) < b₀ (n + N)
    linarith
  have ha : Tendsto a atTop atBot := ha₀.comp (tendsto_add_atTop_nat N)
  have hb : Tendsto b atTop atTop := hb₀.comp (tendsto_add_atTop_nat N)
  have hu : ContMDiffOn P I ∞ (stripMap u.map) S := u.smooth.mono (fun _ hz ↦ hz.2)
  have hb₀ (s : ℝ) : stripMap u.map (s, 0) ∈ nativeTwoLabels L₀ L₁ 0 := by
    change stripMap u.map (s, 0) ∈ L₀
    simpa only [stripMap, chordParameter, projIcc_left, chordStart] using u.atLower (stripParameter s)
  have hb₁ (s : ℝ) : stripMap u.map (s, 1) ∈ nativeTwoLabels L₀ L₁ 1 := by
    change stripMap u.map (s, 1) ∈ L₁
    simpa only [stripMap, chordParameter, projIcc_right, chordFinish] using u.atUpper (stripParameter s)
  have hmψ (n : ℕ) : ∀ t ∈ T, stripMap u.map (a n, t) ∈ ψMinus.source :=
    fun t ht ↦ (hum _ (haA n) t ht).1
  have hpψ (n : ℕ) : ∀ t ∈ T, stripMap u.map (b n, t) ∈ ψPlus.source :=
    fun t ht ↦ (hup _ (hbB n) t ht).1
  have hmsmall (n : ℕ) : ∀ t ∈ T, ‖stripCapSlice ψMinus (stripMap u.map) (a n) t‖ < rm :=
    fun t ht ↦ (hum _ (haA n) t ht).2
  have hpsmall (n : ℕ) : ∀ t ∈ T, ‖stripCapSlice ψPlus (stripMap u.map) (b n) t‖ < rp :=
    fun t ht ↦ (hup _ (hbB n) t ht).2
  have hm (n : ℕ) := contMDiff_stripChartCap ψMinus hu (hmψ n) hballm (hmsmall n)
  have hp (n : ℕ) := contMDiff_stripChartCap ψPlus hu (hpψ n) hballp (hpsmall n)
  have hm₁ (n : ℕ) := fun r hr t ↦ stripChartCap_of_one_le ψMinus (hmψ n) (r := r) hr t
  have hp₁ (n : ℕ) := fun r hr t ↦ stripChartCap_of_one_le ψPlus (hpψ n) (r := r) hr t
  let W : ℕ → SmoothLabelledSquareFamily I I' (nativeTwoLabels L₀ L₁) xMinus xPlus := fun n ↦
    smoothLabelledSquareFamily_of_stripCaps hL hu (hm n) (hp n) hb₀ hb₁
      (stripChartCap_zero ψMinus hxMinus hcentreMinus _ (a n))
      (stripChartCap_zero ψPlus hxPlus hcentrePlus _ (b n)) (hm₁ n) (hp₁ n)
      (stripChartCap_bottom_mem ψMinus hMinus₀ (hmψ n) (hb₀ (a n)) hballm (hmsmall n))
      (stripChartCap_top_mem ψMinus hMinus₁ (hmψ n) (hb₁ (a n)) hballm (hmsmall n))
      (stripChartCap_bottom_mem ψPlus hPlus₀ (hpψ n) (hb₀ (b n)) hballp (hpsmall n))
      (stripChartCap_top_mem ψPlus hPlus₁ (hpψ n) (hb₁ (b n)) hballp (hpsmall n))
  refine ⟨a, b, W, ha, hb, hab, fun _ ↦ rfl, ?_, ?_⟩
  · intro n
    have hhom := labelledHomotopic_familyStripCapsJoin_compactStripSquare
      ψMinus ψPlus hrm hrp hxMinus hcentreMinus hxPlus hcentrePlus hballm hballp
      hMinus₀ hMinus₁ hPlus₀ hPlus₁
      (fun s hs t ht ↦ hum s (hs.trans (haA n)) t ht)
      (fun s hs t ht ↦ hup s ((hbB n).trans hs) t ht)
      u.extendedCompactification u.extendedCompactification_coe
      (u.extendedCompactification_bot hendMinus) (u.extendedCompactification_top hendPlus)
      u.extendedCompactification_lower u.extendedCompactification_upper (W n) rfl
    exact hhom.polygonClass_eq.trans (u.compactStripClass_eq_nativeClass hendMinus hendPlus)
  · have hlim := (hcapm.comp (tendsto_add_atTop_nat N)).sub
      (hcapp.comp (tendsto_add_atTop_nat N))
    simp only [sub_self] at hlim
    apply hlim.congr
    intro n
    change _ = (∫ z in unitSquare, planeAreaDensity form.val
      (stripCapsJoin (stripMap u.map) (stripChartCap ψMinus (stripMap u.map) (a n))
        (stripChartCap ψPlus (stripMap u.map) (b n)) (a n) (b n)) z) - _
    rw [integral_planeAreaDensity_stripCapsJoin (hab n) hu (hm n) (hp n) (hm₁ n) (hp₁ n)]
    dsimp [a, b]
    ring


end JainFirst.Floer
