module

public import JainFirst.Unconditional.Extraction.SmallEnergy.ComponentJets
public import JainFirst.Unconditional.Extraction.SmallEnergy.WindowJets
public import JainFirst.Unconditional.Extraction.SmallEnergy.NativeReparametrization
public import JainFirst.Unconditional.Extraction.SmallEnergy.EquationStructureConvergence
import all JainFirst.Floer.Disc
import all JainFirst.Unconditional.Extraction.SmallEnergy.NativeReparametrization

/-! The exact coefficients of a stable polygon family in a fixed source window. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => (ℝ × ℝ)
local notation "R" => Complex.equivRealProdCLM

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

section Window

variable (D : FloerGeometry (form := form) L) {n m : ℕ}
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (g : ℂ → ℂ)

local notation "P" k:max => FloerGeometry.polygonData D (n + 1) X (ds k)
local notation "Q" => FloerGeometry.polygonData D (m + 1) Y d
local notation "gφ" k:max => (componentGaugeExtension (φ k) ∘ g)

/-- The selected domain structure in the rescaling followed by the fixed chart. -/
def componentWindowStructure (p : OnePoint ℕ) :
    Point → (x : M) → AlmostComplexStructure (TangentSpace I x) :=
  p.elim (nativeChartStructure Q g) (fun k ↦ nativeChartStructure (P k) (gφ k))

/-- The selected Hamiltonian on a constant real direction of the same chart. -/
def componentWindowHamiltonian (v : Point) (p : OnePoint ℕ) : Point → M → ℝ :=
  p.elim (nativeChartHamiltonian Q g v) (fun k ↦ nativeChartHamiltonian (P k) (gφ k) v)

variable {S : Set Point} (hS : UniqueDiffOn ℝ S)
  (hg : ∀ q ∈ S, ContDiffAt ℝ ∞ g (Complex.equivRealProdCLM.symm q))
  (hMap : MapsTo (g ∘ Complex.equivRealProdCLM.symm) S d.surface)
  (hφMap : ∀ k, MapsTo ((φ k).toFun ∘ g ∘ Complex.equivRealProdCLM.symm) S (ds k).surface)

private def windowRead (p : Point × E) : ℂ × E :=
  (g (Complex.equivRealProdCLM.symm p.1), p.2)

include hg in
private theorem contDiffOn_windowRead (T : Set E) :
    ContDiffOn ℝ ∞ (windowRead (E := E) g) (S ×ˢ T) := by
  have hc : ContDiff ℝ ∞ (fun p : Point × E ↦ Complex.equivRealProdCLM.symm p.1) :=
    Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst
  exact (fun p hp ↦
    (((hg p.1 hp.1).comp p hc.contDiffAt).prodMk contDiffAt_snd).contDiffWithinAt)

include hMap in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem windowRead_mapsTo (T : Set E) :
    MapsTo (windowRead (E := E) g) (S ×ˢ T) (d.surface ×ˢ T) :=
  fun _ hp ↦ ⟨hMap hp.1, hp.2⟩

private def componentScalar (α : M) (c : ℂ) (p : OnePoint ℕ) (q : ℂ × E) : ℝ :=
  p.elim
    (fun q' : ℂ × E ↦ V4.componentHamiltonian D Y d DiscAutomorphism.refl c q'.1
      ((extChartAt I α).symm q'.2))
    (fun k q' ↦ V4.componentHamiltonian D X (ds k) (φ k) c q'.1
      ((extChartAt I α).symm q'.2)) q

include hg hMap hφMap in
private theorem componentScalar_comp_smooth (α : M) (c : ℂ) (p : OnePoint ℕ) :
    ContDiffOn ℝ ∞ (componentScalar D X Y ds d φ α c p ∘ windowRead (E := E) g)
      (S ×ˢ (extChartAt I α).target) := by
  let T := (extChartAt I α).target
  have hr := contDiffOn_windowRead g hg T
  have hmap := windowRead_mapsTo d g hMap T
  induction p using OnePoint.rec with
  | infty => exact (componentHamiltonian_smooth_refl D Y d c α).comp hr hmap
  | coe k =>
    intro q hq
    have hu := componentHamiltonian_contDiffWithinAt_of_mem D X (ds k) d (φ k) c α
      (hmap hq) (hφMap k hq.1)
    exact hu.comp q (hr q hq) hmap

include hS hg hMap hφMap in
private theorem componentScalar_comp_jets
    (hCons : V4.SeidelConsistency D) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {π : Fin (n + 2) → Fin (m + 2)} (hφ : V4.ComponentLimit X Y ds d φ π)
    (α : M) (c : ℂ) (hc : c ∈ ({1, Complex.I} : Set ℂ))
    {K : Set (Point × E)} (hK : IsCompact K) (hKS : K ⊆ S ×ˢ (extChartAt I α).target)
    (r : ℕ) :
    TendstoUniformlyOn (fun k : ℕ ↦ iteratedFDerivWithin ℝ r
      (componentScalar D X Y ds d φ α c k ∘ windowRead (E := E) g)
        (S ×ˢ (extChartAt I α).target))
      (iteratedFDerivWithin ℝ r
        (componentScalar D X Y ds d φ α c OnePoint.infty ∘ windowRead (E := E) g)
          (S ×ˢ (extChartAt I α).target)) atTop K := by
  let T := (extChartAt I α).target
  let τ := windowRead (E := E) g
  have hr := contDiffOn_windowRead g hg T
  have hmap := windowRead_mapsTo d g hMap T
  have hK' : IsCompact (τ '' K) := hK.image_of_continuousOn (hr.continuousOn.mono hKS)
  have hK'S : τ '' K ⊆ d.surface ×ˢ T := image_subset_iff.mpr fun q hq ↦ hmap (hKS hq)
  have hC := (hCons.2 n m hn hm X Y ds d φ π hφ).2 α (τ '' K) hK' hK'S
  apply tendstoUniformlyOn_iteratedFDerivWithin_fixed_pullback
    (hS.prod (uniqueDiffOn_extChartAt_target α))
    (d.uniqueDiffOn_surface.prod (uniqueDiffOn_extChartAt_target α))
    hK hKS hr hmap (componentHamiltonian_smooth_refl D Y d c α) ?_ ?_ r
  · refine Eventually.of_forall fun k q hq ↦ ?_
    obtain ⟨p, hp, rfl⟩ := hq
    exact componentHamiltonian_contDiffWithinAt_of_mem D X (ds k) d (φ k) c α
      (hmap (hKS hp)) (hφMap k (hKS hp).1)
  · exact fun j ↦ (hC j).1 c hc

include hg hMap in
private theorem componentWindowHamiltonian_combine (v : Point) (p : OnePoint ℕ)
    {q : Point} (hq : q ∈ S) (x : M) :
    let w := fderiv ℝ g (Complex.equivRealProdCLM.symm q) (Complex.equivRealProdCLM.symm v)
    componentWindowHamiltonian D X Y ds d φ g v p q x =
      w.re * p.elim
        (V4.componentHamiltonian D Y d DiscAutomorphism.refl 1
          (g (Complex.equivRealProdCLM.symm q)) x)
        (fun k ↦ V4.componentHamiltonian D X (ds k) (φ k) 1
          (g (Complex.equivRealProdCLM.symm q)) x) +
      w.im * p.elim
        (V4.componentHamiltonian D Y d DiscAutomorphism.refl Complex.I
          (g (Complex.equivRealProdCLM.symm q)) x)
        (fun k ↦ V4.componentHamiltonian D X (ds k) (φ k) Complex.I
          (g (Complex.equivRealProdCLM.symm q)) x) := by
  let z := Complex.equivRealProdCLM.symm q
  let w := fderiv ℝ g z (Complex.equivRealProdCLM.symm v)
  have hd := (hg q hq).differentiableAt (by simp)
  have hz : g z ∈ d.surface := hMap hq
  change componentWindowHamiltonian D X Y ds d φ g v p q x = _
  induction p using OnePoint.rec with
  | infty =>
    change nativeChartHamiltonian Q g v q x = _
    rw [nativeChartHamiltonian_apply Q g hd]
    have hId : fderivWithin ℝ (id : ℂ → ℂ) closedDisc (g (Complex.equivRealProdCLM.symm q)) =
        ContinuousLinearMap.id ℝ ℂ :=
      fderivWithin_id (DiscAutomorphism.uniqueDiffOn_closedDisc _ hz.1)
    simp [V4.componentHamiltonian, DiscAutomorphism.refl, hId]
  | coe k =>
    let f := φ k
    have hf := (componentGaugeExtension_contDiffAt f hz.1).differentiableAt (by simp)
    have hcomp := hf.comp z hd
    change nativeChartHamiltonian (P k) (gφ k) v q x = _
    rw [nativeChartHamiltonian_apply (P k) (gφ k) hcomp, fderiv_comp _ hf hd,
      ContinuousLinearMap.comp_apply, componentGaugeExtension_fderiv f hz.1]
    have he : (gφ k) z = f.toFun (g z) := componentGaugeExtension_eqOn f hz.1
    change ((fderivWithin ℝ f.toFun closedDisc (g z)) w).re *
        (P k).hamiltonianReal ((gφ k) z) x +
      ((fderivWithin ℝ f.toFun closedDisc (g z)) w).im *
        (P k).hamiltonianImag ((gφ k) z) x = _
    rw [he]
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    have hlinear : (fderivWithin ℝ f.toFun closedDisc (g z)) w =
        w.re • (fderivWithin ℝ f.toFun closedDisc (g z)) 1 +
          w.im • (fderivWithin ℝ f.toFun closedDisc (g z)) Complex.I := by
      conv_lhs => rw [hw]
      simp only [map_add, map_smul]
    rw [hlinear]
    simp only [OnePoint.elim_some, V4.componentHamiltonian, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    dsimp only [f, w, z]
    ring

include hS hg hMap hφMap in
/-- The literal covector readout has the same compact-uniform jets after the fixed
coordinate change. Both scalar components of the original covector are used. -/
theorem componentWindowHamiltonian_chart_jets
    (hCons : V4.SeidelConsistency D) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {π : Fin (n + 2) → Fin (m + 2)} (hφ : V4.ComponentLimit X Y ds d φ π)
    (α : M) (v : Point) :
    let T := S ×ˢ (extChartAt I α).target
    let Kf (p : OnePoint ℕ) (q : Point × E) :=
      componentWindowHamiltonian D X Y ds d φ g v p q.1 ((extChartAt I α).symm q.2)
    (∀ p, ContDiffOn ℝ ∞ (Kf p) T) ∧
      ∀ (r : ℕ) (K : Set (Point × E)), K ⊆ T → IsCompact K →
        TendstoUniformlyOn (fun k : ℕ ↦ iteratedFDerivWithin ℝ r (Kf k) T)
          (iteratedFDerivWithin ℝ r (Kf OnePoint.infty) T) atTop K := by
  intro T Kf
  let w (q : Point × E) := fderiv ℝ g (Complex.equivRealProdCLM.symm q.1)
    (Complex.equivRealProdCLM.symm v)
  let f (c : ℂ) (p : OnePoint ℕ) :=
    componentScalar D X Y ds d φ α c p ∘ windowRead (E := E) g
  have hW : ContDiffOn ℝ ∞ w T := by
    intro q hq
    have hq' : q.1 ∈ S := hq.1
    have hd := (((hg q.1 hq').fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := Complex.equivRealProdCLM.symm v)))
    exact (hd.comp q (Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Point × E → Point))).contDiffAt).contDiffWithinAt
  have hRe := Complex.reCLM.contDiff.comp_contDiffOn hW
  have hIm := Complex.imCLM.contDiff.comp_contDiffOn hW
  have hf c p : ContDiffOn ℝ ∞ (f c p) T :=
    componentScalar_comp_smooth D X Y ds d φ g hg hMap hφMap α c p
  let v₀ (p : OnePoint ℕ) (q : Point × E) := (w q).re * f 1 p q
  let v₁ (p : OnePoint ℕ) (q : Point × E) := (w q).im * f Complex.I p q
  have h₀ p : ContDiffOn ℝ ∞ (v₀ p) T := hRe.mul (hf 1 p)
  have h₁ p : ContDiffOn ℝ ∞ (v₁ p) T := hIm.mul (hf Complex.I p)
  have he (p : OnePoint ℕ) : EqOn (Kf p) (fun q ↦ v₀ p q + v₁ p q) T := by
    intro q hq
    induction p using OnePoint.rec with
    | infty =>
      simpa only [Kf, v₀, v₁, f, componentScalar, windowRead, Function.comp_apply,
        OnePoint.elim_infty, w] using
        componentWindowHamiltonian_combine D X Y ds d φ g hg hMap v OnePoint.infty
          hq.1 ((extChartAt I α).symm q.2)
    | coe k =>
      simpa only [Kf, v₀, v₁, f, componentScalar, windowRead, Function.comp_apply,
        OnePoint.elim_some, w] using
        componentWindowHamiltonian_combine D X Y ds d φ g hg hMap v k
          hq.1 ((extChartAt I α).symm q.2)
  refine ⟨fun p ↦ ((h₀ p).add (h₁ p)).congr (he p), ?_⟩
  intro r K hKS hK
  have ht : UniqueDiffOn ℝ T := hS.prod (uniqueDiffOn_extChartAt_target (I := I) α)
  have hj (c : ℂ) (hc : c ∈ ({1, Complex.I} : Set ℂ)) (j : ℕ) :=
    componentScalar_comp_jets D X Y ds d φ g hS hg hMap hφMap hCons hn hm hφ α c hc hK hKS j
  let scale := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have hj₀ : TendstoUniformlyOn (fun k : ℕ ↦ iteratedFDerivWithin ℝ r (v₀ k) T)
      (iteratedFDerivWithin ℝ r (v₀ OnePoint.infty) T) atTop K :=
    tendstoUniformlyOn_iteratedFDerivWithin_fixed_clm_apply ht hK hKS
      (scale.contDiff.comp_contDiffOn hRe) (hf 1 OnePoint.infty) (Eventually.of_forall fun k ↦ hf 1 k)
      (hj 1 (by simp)) r
  have hj₁ : TendstoUniformlyOn (fun k : ℕ ↦ iteratedFDerivWithin ℝ r (v₁ k) T)
      (iteratedFDerivWithin ℝ r (v₁ OnePoint.infty) T) atTop K :=
    tendstoUniformlyOn_iteratedFDerivWithin_fixed_clm_apply ht hK hKS
      (scale.contDiff.comp_contDiffOn hIm) (hf Complex.I OnePoint.infty)
      (Eventually.of_forall fun k ↦ hf Complex.I k) (hj Complex.I (by simp)) r
  have hjPair := uniformContinuous_add.comp_tendstoUniformlyOn (hj₀.prodMk hj₁)
  have hdiag : Tendsto (fun k : ℕ ↦ (k, k)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_id
  have hjS : TendstoUniformlyOn
      (fun k : ℕ ↦ fun q ↦ iteratedFDerivWithin ℝ r (v₀ k) T q +
        iteratedFDerivWithin ℝ r (v₁ k) T q)
      (fun q ↦ iteratedFDerivWithin ℝ r (v₀ OnePoint.infty) T q +
        iteratedFDerivWithin ℝ r (v₁ OnePoint.infty) T q) atTop K :=
    fun U hU ↦ hdiag.eventually (hjPair U hU)
  have hjEq (p : OnePoint ℕ) (q : Point × E) (hq : q ∈ K) :
      iteratedFDerivWithin ℝ r (Kf p) T q =
        iteratedFDerivWithin ℝ r (v₀ p) T q + iteratedFDerivWithin ℝ r (v₁ p) T q :=
    (iteratedFDerivWithin_congr (he p) (hKS hq) r).trans
      (iteratedFDerivWithin_add_apply ((h₀ p q (hKS hq)).of_le (by simp))
        ((h₁ p q (hKS hq)).of_le (by simp)) ht (hKS hq))
  exact (hjS.congr (Eventually.of_forall fun k q hq ↦ (hjEq k q hq).symm)).congr_right
    (fun q hq ↦ (hjEq OnePoint.infty q hq).symm)

private def componentEndomorphism (α : M) (p : OnePoint ℕ) : (ℂ × E) → E →L[ℝ] E :=
  p.elim (V4.componentStructure D Y d DiscAutomorphism.refl α)
    (fun k ↦ V4.componentStructure D X (ds k) (φ k) α)

variable [FiniteDimensional ℝ E]

include hS hg hMap hφMap in
/-- The literal almost complex endomorphism has compact-uniform within jets in
the same source window and the same target trivialization. -/
theorem componentWindowStructure_chart_jets
    (hCons : V4.SeidelConsistency D) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {π : Fin (n + 2) → Fin (m + 2)} (hφ : V4.ComponentLimit X Y ds d φ π)
    (α : M) :
    let T := S ×ˢ (extChartAt I α).target
    let Jf (p : OnePoint ℕ) := Floer.almostComplexInChartAt I α
      (componentWindowStructure D X Y ds d φ g p)
    (∀ p, ContDiffOn ℝ ∞ (Jf p) T) ∧
      ∀ (r : ℕ) (K : Set (Point × E)), K ⊆ T → IsCompact K →
        TendstoUniformlyOn (fun k : ℕ ↦ iteratedFDerivWithin ℝ r (Jf k) T)
          (iteratedFDerivWithin ℝ r (Jf OnePoint.infty) T) atTop K := by
  intro T Jf
  let V := (extChartAt I α).target
  let τ := windowRead (E := E) g
  let f := componentEndomorphism D X Y ds d φ α
  have hr := contDiffOn_windowRead g hg V
  have hmap := windowRead_mapsTo d g hMap V
  have hf₀ : ContDiffOn ℝ ∞ (f OnePoint.infty) (d.surface ×ˢ V) :=
    V4.polygonStructure_contDiffOn_inTangentCoordinates Q α
  have he (p : OnePoint ℕ) : EqOn (Jf p) (f p ∘ τ) T := by
    induction p using OnePoint.rec with
    | infty =>
      intro q _
      exact nativeChartStructure_inChartAt Q g α q
    | coe k =>
      intro q hq
      change Floer.almostComplexInChartAt I α (nativeChartStructure (P k) (gφ k)) q = _
      rw [nativeChartStructure_inChartAt]
      have h : componentGaugeExtension (φ k) (g (Complex.equivRealProdCLM.symm q.1)) =
          (φ k).toFun (g (Complex.equivRealProdCLM.symm q.1)) :=
        componentGaugeExtension_eqOn (φ k) (hMap hq.1).1
      change inTangentCoordinates I I id id
        ((P k).complexStructure (componentGaugeExtension (φ k)
          (g (Complex.equivRealProdCLM.symm q.1)))).toEndomorphism α
        ((extChartAt I α).symm q.2) = _
      rw [h]
      rfl
  refine ⟨?_, ?_⟩
  · intro p
    apply ContDiffOn.congr _ (he p)
    induction p using OnePoint.rec with
    | infty => exact hf₀.comp hr hmap
    | coe k =>
      intro q hq
      have hq' := componentStructure_contDiffWithinAt_of_mem D X (ds k) d (φ k) α
        (hmap hq) (hφMap k hq.1)
      exact hq'.comp q (hr q hq) hmap
  · intro r K hKS hK
    have hK' : IsCompact (τ '' K) := hK.image_of_continuousOn (hr.continuousOn.mono hKS)
    have hK'S : τ '' K ⊆ d.surface ×ˢ V := image_subset_iff.mpr fun q hq ↦ hmap (hKS hq)
    have hc := (hCons.2 n m hn hm X Y ds d φ π hφ).2 α (τ '' K) hK' hK'S
    have hj := tendstoUniformlyOn_iteratedFDerivWithin_fixed_pullback
      (hS.prod (uniqueDiffOn_extChartAt_target α))
      (d.uniqueDiffOn_surface.prod (uniqueDiffOn_extChartAt_target α))
      hK hKS hr hmap hf₀ (f := fun k : ℕ ↦ f k) ?_ (fun j ↦ (hc j).2) r
    · exact (hj.congr (Eventually.of_forall fun k q hq ↦
        (iteratedFDerivWithin_congr (he k) (hKS hq) r).symm)).congr_right
        (fun q hq ↦ (iteratedFDerivWithin_congr (he OnePoint.infty) (hKS hq) r).symm)
    · refine Eventually.of_forall fun k q hq ↦ ?_
      obtain ⟨p, hp, rfl⟩ := hq
      exact componentStructure_contDiffWithinAt_of_mem D X (ds k) d (φ k) α
        (hmap (hKS hp)) (hφMap k (hKS hp).1)

end Window

end JainFirst.Unconditional.Extraction.SmallEnergy
