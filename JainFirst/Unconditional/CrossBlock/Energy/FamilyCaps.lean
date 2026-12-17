module

public import JainFirst.Pairwise.StripNativeAreaClass
public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily
import all JainFirst.StripCapsChart
import all JainFirst.StripCapsSquare
import all JainFirst.StripCapsHomotopy
import all JainFirst.StripRelativeClass
import all JainFirst.StripEnergyClassFinalHomotopy

/-!
# Strip energy as labelled area, one native model per boundary label

`Strip.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian` (`StripNativeAreaClass.lean`) reads
the energy of an actual finite-energy strip with constant ends as the area evaluation of its
native labelled class. It needs one common smooth model for the two boundary labels, because the
smooth capped squares it uses (`SmoothLabelledSquare`) carry one model. The two boundary supports
of the fixed cylinder are images of manifolds with different models, so this file redoes the same
argument with one model per label (`areaEvaluationFamily`):

* `labelledHomotopic_cappedJoin_compactStripSquare`: the labelled homotopy of
  `labelledHomotopic_stripCapsJoin_compactStripSquare`, stated for the labelled square of the cap
  join itself; its proof never used the smooth structure of the labels;
* `areaEvaluationFamily_labelledSquare_eq_setIntegral`: a labelled square with a smooth plane map
  and smooth side curves (each in its own label model) has area the integral of the area density;
* `strip_areaEvaluationFamily_eq_energy_sub_hamiltonian`: the energy readback.

The maps, caps, cutoffs, labelled homotopy, cap estimates and full-window limit are the original
ones. The target need not be compact: the only geometric inputs at the ends are centred
symplectic charts carrying both labels to linear subspaces.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock

open JainFirst JainFirst.Floer JainFirst.PolygonClass JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "χ" => Real.smoothTransition
local notation "𝕀" => unitInterval

/-! ### The labelled homotopy of a cap join, without label models -/

section Homotopy

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {L : Fin 2 → Set M} {xm xp : M}

/-- **Capped squares represent the compactified strip** (`labelledHomotopic_stripCapsJoin_compactStripSquare`
for a labelled square given by the cap join itself, with no smooth structure on the labels). -/
theorem labelledHomotopic_cappedJoin_compactStripSquare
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
    (w : LabelledSquare L xm xp)
    (hw : ∀ p, w.toContinuousMap p =
      stripCapsJoin u (stripChartCap ψm u a) (stripChartCap ψp u b) a b (p.1, p.2)) :
    w.LabelledHomotopic (compactStripSquare v hvm hvp hv₀ hv₁) := by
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
    have hw' : windowParam a b (1 / 3) = a := by
      rw [windowParam, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero,
        add_zero]
    rw [leftPiece, windowPiece, hp, hw', Real.smoothTransition.one_of_one_le (by norm_num),
      one_smul, chart_symm_apply ψm (hsm p.1 _).1]
    ring_nf
  have hjoin₂ (p : 𝕀 × (𝕀 × 𝕀)) (hp : (p.2.1 : ℝ) = 2 / 3) :
      windowPiece v a b p = rightPiece ψp v b p := by
    have hw' : windowParam a b (2 / 3) = b := by
      rw [windowParam, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
      ring
    rw [windowPiece, rightPiece, hp, hw', Real.smoothTransition.one_of_one_le
      (by norm_num), one_smul, chart_symm_apply ψp (hsp p.1 _).1]
    ring_nf
  have hcont : Continuous (capsHomotopyFun ψm ψp v a b) := by
    refine Continuous.if_le hcm (Continuous.if_le hcw hcp (by fun_prop) continuous_const
      hjoin₂) (by fun_prop) continuous_const fun p hp ↦ ?_
    have h : (p.2.1 : ℝ) ≤ 2 / 3 := by rw [hp]; norm_num
    simp only [h, ↓reduceIte]
    exact hjoin₁ p hp
  -- the two ends of the homotopy
  have hstart (q : 𝕀 × 𝕀) : capsHomotopyFun ψm ψp v a b (0, q) = w.toContinuousMap q := by
    rw [hw]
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
  let G : w.toContinuousMap.Homotopy cs'.toContinuousMap :=
    { toFun := capsHomotopyFun ψm ψp v a b
      continuous_toFun := hcont
      map_zero_left := hstart
      map_one_left := hend }
  have hG : w.LabelledHomotopic cs' := by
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

end Homotopy

/-! ### The labelled square of a plane map -/

section Square

variable {M : Type} [TopologicalSpace M] {L : Fin 2 → Set M} {xm xp : M}

/-- The labelled square of a continuous map of the plane with labelled horizontal sides and
constant vertical sides. -/
def planeLabelledSquare (W : ℝ × ℝ → M) (hW : Continuous W)
    (hbottom : ∀ s, W (s, 0) ∈ L 0) (htop : ∀ s, W (s, 1) ∈ L 1)
    (hleft : ∀ t, W (0, t) = xm) (hright : ∀ t, W (1, t) = xp) : LabelledSquare L xm xp where
  toContinuousMap := ⟨fun p ↦ W (p.1, p.2),
    hW.comp (continuous_subtype_val.prodMap continuous_subtype_val)⟩
  mem_bottom s := hbottom s
  mem_top s := htop s
  apply_left t := hleft t
  apply_right t := hright t

theorem planeLabelledSquare_apply (W : ℝ × ℝ → M) (hW : Continuous W)
    (hbottom : ∀ s, W (s, 0) ∈ L 0) (htop : ∀ s, W (s, 1) ∈ L 1)
    (hleft : ∀ t, W (0, t) = xm) (hright : ∀ t, W (1, t) = xp) (p : 𝕀 × 𝕀) :
    (planeLabelledSquare W hW hbottom htop hleft hright).toContinuousMap p = W (p.1, p.2) := rfl

end Square

/-! ### Area of a smooth labelled square, one model per label -/

section Area

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  {L : Fin 2 → Set M} {F H' : Fin 2 → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (H' j)] (I' : ∀ j, ModelWithCorners ℝ (F j) (H' j))
  [∀ j, ChartedSpace (H' j) (L j)] [∀ j, SigmaCompactSpace (L j)]
  [∀ j, IsManifold (I' j) ∞ (L j)]

/-- **Area of a smooth labelled square, one model per label.** A labelled square given by a map of
the plane smooth near the unit square, whose bottom and top edges are restrictions of curves smooth
near the unit interval in the respective label models, has area evaluation the integral of the
area density over the unit square (`areaEvaluation_polygonClass_eq_setIntegral`, one model per
label). -/
theorem areaEvaluationFamily_labelledSquare_eq_setIntegral (σ : SmoothTwoForm I M)
    (hclosed : mextDeriv σ.val = 0)
    (hSmooth : ∀ j, ContMDiff (I' j) I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : L j → M) σ.val = 0)
    {xm xp : M} (w : LabelledSquare L xm xp)
    {W : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsq : unitSquare ⊆ U)
    (hW : ContMDiffOn P I ∞ W U) (hWw : ∀ p, w.toContinuousMap p = W (p.1, p.2))
    {γ₀ : ℝ → L 0} {V₀ : Set ℝ} (hV₀ : IsOpen V₀) (hsq₀ : Icc 0 1 ⊆ V₀)
    (hγ₀ : ContMDiffOn 𝓘(ℝ, ℝ) (I' 0) ∞ γ₀ V₀)
    (hγ₀w : ∀ s : unitInterval, (γ₀ s : M) = w.toContinuousMap (s, 0))
    {γ₁ : ℝ → L 1} {V₁ : Set ℝ} (hV₁ : IsOpen V₁) (hsq₁ : Icc 0 1 ⊆ V₁)
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) (I' 1) ∞ γ₁ V₁)
    (hγ₁w : ∀ s : unitInterval, (γ₁ s : M) = w.toContinuousMap (s, 1)) :
    areaEvaluationFamily L I' σ hclosed hSmooth hVan w.polygonClass =
      ∫ z in unitSquare, planeAreaDensity σ.val W z := by
  let e₀ := ((smoothSingularSubcomplex (I' 0) (L 0) : SSet).ιChainComplex (R := Zₘ)
    (intervalEdge hV₀ hsq₀ hγ₀)).hom 1
  let e₁ := ((smoothSingularSubcomplex (I' 1) (L 1) : SSet).ιChainComplex (R := Zₘ)
    (intervalEdge hV₁ hsq₁ hγ₁)).hom 1
  have hb := smoothChainInclusion_intervalEdge hV₀ hsq₀ hγ₀ w.bottomPath fun z ↦
    Subtype.ext (by rw [LabelledSquare.coe_bottomPath, ← hγ₀w, coe_simplexWeight])
  have ht := smoothChainInclusion_intervalEdge hV₁ hsq₁ hγ₁ w.topPath fun z ↦
    Subtype.ext (by rw [LabelledSquare.coe_topPath, ← hγ₁w, coe_simplexWeight])
  have hrep : w.polygonClass = PolygonClass.ofChains (X := TopCat.of M) L
      ((PolygonClass.smoothChainInclusion (N := M) I).f 2 (squareSmoothChain hU hsq hW))
      (PolygonClass.side (X := TopCat.of M) L 0 1
          ((PolygonClass.smoothChainInclusion (N := L 0) (I' 0)).f 1 e₀) +
        PolygonClass.side (X := TopCat.of M) L 1 1
          ((PolygonClass.smoothChainInclusion (N := L 1) (I' 1)).f 1 (-e₁))) := by
    rw [LabelledSquare.polygonClass_eq, smoothChainInclusion_squareSmoothChain hU hsq hW _ hWw,
      map_neg, map_neg, hb, ht, sub_eq_add_neg, sub_eq_add_neg]
  rw [hrep, ← integrationIntCochain_squareSmoothChain hU hsq hW σ]
  have hsplit : ∀ c l l', ofChains (X := TopCat.of M) L c (l + l') =
      (ofChains (X := TopCat.of M) L c 0 + ofChains (X := TopCat.of M) L 0 l) +
        ofChains (X := TopCat.of M) L 0 l' := by
    intro c l l'
    rw [← ofChains_add, ← ofChains_add]
    simp
  rw [hsplit, map_add, map_add, areaEvaluationFamily_ambient L I' σ hclosed hSmooth hVan,
    areaEvaluationFamily_side L I' σ hclosed hSmooth hVan 0 e₀,
    areaEvaluationFamily_side L I' σ hclosed hSmooth hVan 1 (-e₁), add_zero, add_zero]

end Area

/-! ### The energy readback -/

section Readback

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F H' : Fin 2 → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)] [∀ j, TopologicalSpace (H' j)]
  {I' : ∀ j, ModelWithCorners ℝ (F j) (H' j)}
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  [∀ j, ChartedSpace (H' j) (nativeTwoLabels L₀ L₁ j)]
  [∀ j, IsManifold (I' j) ∞ (nativeTwoLabels L₀ L₁ j)]
  [∀ j, SigmaCompactSpace (nativeTwoLabels L₀ L₁ j)]
  {input output : HamiltonianChord D L₀ L₁}

/-- **Energy readback, one native model per boundary label.** For a finite-energy strip with
constant ends and centred symplectic charts at both ends carrying both labels to linear
subspaces, the area evaluation (one smooth model per label) of its native labelled class is its
energy minus the Hamiltonian end correction. This is
`Strip.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian` with `areaEvaluationFamily`; the
smooth capped representatives and the limit are the original ones. -/
theorem strip_areaEvaluationFamily_eq_energy_sub_hamiltonian
    (u : Strip D input output) (hω : form.IsNondegenerate)
    (hclosed : mextDeriv form.val = 0)
    (hL : ∀ j, IsSmoothEmbedding (I' j) I ∞ (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : nativeTwoLabels L₀ L₁ j → M) form.val = 0)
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
    areaEvaluationFamily (nativeTwoLabels L₀ L₁) I' form hclosed
      (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass) =
        u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral) := by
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
    simpa only [stripMap, chordParameter, projIcc_left, chordStart] using
      u.atLower (stripParameter s)
  have hb₁ (s : ℝ) : stripMap u.map (s, 1) ∈ nativeTwoLabels L₀ L₁ 1 := by
    change stripMap u.map (s, 1) ∈ L₁
    simpa only [stripMap, chordParameter, projIcc_right, chordFinish] using
      u.atUpper (stripParameter s)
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
  -- the cap joins and their labelled squares
  let W : ℕ → ℝ × ℝ → M := fun n ↦ stripCapsJoin (stripMap u.map)
    (stripChartCap ψMinus (stripMap u.map) (a n)) (stripChartCap ψPlus (stripMap u.map) (b n))
    (a n) (b n)
  have hW (n : ℕ) : ContMDiff P I ∞ (W n) :=
    contMDiff_stripCapsJoin hu (hm n) (hp n) (hm₁ n) (hp₁ n)
  have hbottom (n : ℕ) (s : ℝ) : W n (s, 0) ∈ nativeTwoLabels L₀ L₁ 0 := by
    dsimp only [W, stripCapsJoin]
    split_ifs
    · exact stripChartCap_bottom_mem ψMinus hMinus₀ (hmψ n) (hb₀ (a n)) hballm (hmsmall n) _
    · simpa [stripCapsWindow] using hb₀ (a n + (b n - a n) * χ (6 * s - 5 / 2))
    · exact stripChartCap_bottom_mem ψPlus hPlus₀ (hpψ n) (hb₀ (b n)) hballp (hpsmall n) _
  have htop (n : ℕ) (s : ℝ) : W n (s, 1) ∈ nativeTwoLabels L₀ L₁ 1 := by
    dsimp only [W, stripCapsJoin]
    split_ifs
    · exact stripChartCap_top_mem ψMinus hMinus₁ (hmψ n) (hb₁ (a n)) hballm (hmsmall n) _
    · simpa [stripCapsWindow] using hb₁ (a n + (b n - a n) * χ (6 * s - 5 / 2))
    · exact stripChartCap_top_mem ψPlus hPlus₁ (hpψ n) (hb₁ (b n)) hballp (hpsmall n) _
  have hleft (n : ℕ) (t : ℝ) : W n (0, t) = xMinus := by
    simpa [W, stripCapsJoin] using
      stripChartCap_zero ψMinus hxMinus hcentreMinus (stripMap u.map) (a n) t
  have hright (n : ℕ) (t : ℝ) : W n (1, t) = xPlus := by
    norm_num [W, stripCapsJoin]
    exact stripChartCap_zero ψPlus hxPlus hcentrePlus (stripMap u.map) (b n) t
  let w : ℕ → LabelledSquare (nativeTwoLabels L₀ L₁) xMinus xPlus := fun n ↦
    planeLabelledSquare (W n) (hW n).continuous (hbottom n) (htop n) (hleft n) (hright n)
  -- each labelled square carries the native class of the strip
  have hclass (n : ℕ) : (w n).polygonClass = nativeClassUnrelabel L₀ L₁ u.polygonClass := by
    have hhom := labelledHomotopic_cappedJoin_compactStripSquare
      ψMinus ψPlus hrm hrp hxMinus hcentreMinus hxPlus hcentrePlus hballm hballp
      hMinus₀ hMinus₁ hPlus₀ hPlus₁
      (fun s hs t ht ↦ hum s (hs.trans (haA n)) t ht)
      (fun s hs t ht ↦ hup s ((hbB n).trans hs) t ht)
      u.extendedCompactification u.extendedCompactification_coe
      (u.extendedCompactification_bot hendMinus) (u.extendedCompactification_top hendPlus)
      u.extendedCompactification_lower u.extendedCompactification_upper (w n) (fun _ ↦ rfl)
    exact hhom.polygonClass_eq.trans (u.compactStripClass_eq_nativeClass hendMinus hendPlus)
  -- each labelled square has area the integral of its plane map
  have hcurve (n : ℕ) (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ ↦ W n (s, t)) :=
    (hW n).comp (show ContDiff ℝ ∞ (fun s : ℝ ↦ (s, t)) from
      contDiff_id.prodMk contDiff_const).contMDiff
  have harea (n : ℕ) :
      areaEvaluationFamily (nativeTwoLabels L₀ L₁) I' form hclosed
        (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass) =
          ∫ z in unitSquare, planeAreaDensity form.val (W n) z := by
    rw [← hclass n]
    exact areaEvaluationFamily_labelledSquare_eq_setIntegral I' form hclosed
      (fun j ↦ (hL j).contMDiff) hVan (w n) isOpen_univ (subset_univ _) (hW n).contMDiffOn
      (fun _ ↦ rfl) (γ₀ := fun s ↦ ⟨W n (s, 0), hbottom n s⟩) isOpen_univ (subset_univ _)
      (contMDiff_stripCap_labelCurve (hL 0) (hcurve n 0) (hbottom n)).contMDiffOn (fun _ ↦ rfl)
      (γ₁ := fun s ↦ ⟨W n (s, 1), htop n s⟩) isOpen_univ (subset_univ _)
      (contMDiff_stripCap_labelCurve (hL 1) (hcurve n 1) (htop n)).contMDiffOn (fun _ ↦ rfl)
  -- the square integrals differ from the window integrals by the vanishing cap areas
  have hcap : Tendsto (fun n ↦ (∫ z in unitSquare, planeAreaDensity form.val (W n) z) -
      ∫ z in Icc (a n) (b n) ×ˢ T, stripSymplecticAreaDensity form (stripMap u.map) z)
        atTop (𝓝 0) := by
    have hlim := (hcapm.comp (tendsto_add_atTop_nat N)).sub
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
  have hlim := hcap.add (u.tendsto_integral_symplecticArea_full_windows hω ha hb)
  simp only [zero_add] at hlim
  have hconstant : Tendsto (fun _ : ℕ ↦
      areaEvaluationFamily (nativeTwoLabels L₀ L₁) I' form hclosed
        (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass))
      atTop (𝓝 (u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral))) := by
    apply hlim.congr
    intro n
    rw [sub_add_cancel, harea n]
  exact tendsto_nhds_unique tendsto_const_nhds hconstant

end Readback

end JainFirst.Unconditional.CrossBlock
