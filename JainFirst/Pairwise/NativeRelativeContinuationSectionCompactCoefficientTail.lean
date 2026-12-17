module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordJet
public import JainFirst.Native.StripAnalysis.CRCoefficientCore

/-!
# The exact time symbols and tail rates of the retained compact operator

A tail estimate for the same finite background passes through the
original smooth finite readout to the literal principal/potential pair.
The full limiting jet therefore produces smooth bounded time symbols
and their unchanged decay rate, in the same completed state operator.

The parameter out below follows the generic signed-operator convention:
true means atTop, false means atBot. Original continuation end flags are
converted by Boolean negation at the eventual geometric composition.
No cap-one family, new operator, state norm, or spectral hypothesis is
introduced. This source is uncompiled research.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" positive => ite (positive = true) (atTop : Filter ℝ) atBot
local notation "ν" => (volume.restrict openStrip : Measure Point)

-- Bind the canonical product and continuous-linear-map structures of the
-- existing finite first jet. No additional structure or analytic input is assumed.
public local instance compactTailJetNormedSpace
    (index : Type) [Fintype index] : NormedSpace ℝ (CompactReadoutJet index) := by
  let _ : NormedSpace ℝ (CompactReadoutFeature index) := by
    unfold CompactReadoutFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (CompactReadoutFeature index) :=
    smulCommClass_self ℝ (CompactReadoutFeature index)
  let _ : Module ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

-- Expose the very same scalar structures directly for continuous-linear-map
-- constructors, which synthesize Module before using NormedSpace.
public local instance compactTailJetModule
    (index : Type) [Fintype index] : Module ℝ (CompactReadoutJet index) :=
  (compactTailJetNormedSpace index).toModule

public local instance compactTailJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

public local instance compactTailJetFibreModule
    (index : Type) [Fintype index] :
    Module ℝ (CompactReadoutJet index × (index → R²)) :=
  (compactTailJetFibreNormedSpace index).toModule

-- Bind the canonical operator-norm structure required by the same fibre
-- inclusion used in both readout derivatives below.
public local instance compactTailInrNormedAddCommGroup
    (index : Type) [Fintype index] :
    NormedAddCommGroup ((index → R²) →L[ℝ]
      (CompactReadoutJet index × (index → R²))) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := index → R²)
    (F := CompactReadoutJet index × (index → R²))
    (σ₁₂ := RingHom.id ℝ)

public local instance compactTailInrNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ
      ((index → R²) →L[ℝ] (CompactReadoutJet index × (index → R²))) := by
  let _ : SMulCommClass ℝ ℝ (CompactReadoutJet index × (index → R²)) :=
    smulCommClass_self ℝ (CompactReadoutJet index × (index → R²))
  exact ContinuousLinearMap.toNormedSpace
    (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := index → R²)
    (F := CompactReadoutJet index × (index → R²)) (σ₁₂ := RingHom.id ℝ)

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Jet" => CompactReadoutJet (Dart Edge)

local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "StateJet" => Fibre × Fibre × Fibre

namespace RetainedCompactSectionConstruction

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem stateCoefficient_limit_of_fullBackground
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (out : Bool) (a : ℝ → Jet) {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail out) (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ᶠ s in tail out, ∀ t ∈ Width, ‖P.reference.background (s,t) - a t‖ ≤ B * ρ s) :
    let J₀ (t : ℝ) : Endo := P.principal (p₀, a t, 0)
    let Z₀ (t : ℝ) : Endo := fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, a t, x)) 0
    (∀ t ∈ Width, a t ∈ closure (range P.reference.background)) ∧
    ∃ B' ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖P.statePrincipal (s,t) - J₀ t‖ + ‖P.statePotential (s,t) - Z₀ t‖ ≤ B' * ρ s := by
  let K := closure (range P.reference.background)
  have hc : IsCompact K := P.reference.background.isBounded_range.isCompact_closure
  have ha (t : ℝ) (ht : t ∈ Width) : a t ∈ K := by
    have H := hρ.const_mul B
    rw [mul_zero] at H
    have hT : Tendsto (fun s : ℝ ↦ P.reference.background (s,t)) (tail out) (𝓝 (a t)) := by
      refine (tendsto_iff_norm_sub_tendsto_zero
        (E := Jet) (f := fun s : ℝ ↦ P.reference.background (s,t))
        (a := tail out) (b := a t)).2 ?_
      exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) (hTail.mono (fun _ h ↦ h t ht)) H
    let _ : (tail out).NeBot := by
      cases out
      · change (atBot : Filter ℝ).NeBot
        infer_instance
      · change (atTop : Filter ℝ).NeBot
        infer_instance
    exact isClosed_closure.mem_of_tendsto hT (Eventually.of_forall fun s ↦ subset_closure (mem_range_self (s,t)))
  refine ⟨ha, ?_⟩
  let G (q : Jet × Fibre) : Endo := P.principal (p₀, q)
  let H (q : Jet × Fibre) : Fibre := P.zeroth (p₀, q)
  let U := P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius
  have hU : IsOpen U := P.reference.backgroundDomain_open.prod isOpen_ball
  have hG : ContDiffOn ℝ ∞ G U := contDiffOn_coeff_freeze p₀ P.principal_smooth
  have hH : ContDiffOn ℝ ∞ H U := contDiffOn_coeff_freeze p₀ P.zeroth_smooth
  let c (p : Jet) : Endo × Endo :=
    (G (p,(0 : Fibre)), (fderiv ℝ H (p,(0 : Fibre))).comp
      (ContinuousLinearMap.inr ℝ Jet Fibre))
  have hInto : MapsTo (fun p : Jet ↦ (p, (0 : Fibre))) P.reference.backgroundDomain U :=
    fun p hp ↦ ⟨hp, mem_ball_self P.reference.tube.radius_pos⟩
  have hcC : ContDiffOn ℝ ∞ c P.reference.backgroundDomain :=
    (hG.comp (contDiffOn_id.prodMk contDiffOn_const) hInto).prodMk
      (((hH.fderiv_of_isOpen (m := ∞) hU (by simp)).comp
        (contDiffOn_id.prodMk contDiffOn_const) hInto).clm_comp
          (contDiffOn_const (𝕜 := ℝ) (c := ContinuousLinearMap.inr ℝ Jet Fibre)))
  obtain ⟨D,hD,U',hU',hKU',he⟩ := JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_smoothReadout_eq_near_compact hc P.reference.backgroundDomain_open P.reference.background_mem c hcC
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Jet) R).exists_bound_of_continuousOn
    (hD.continuous_fderiv (by simp)).continuousOn
  let M' := max 0 M
  refine ⟨2 * M' * B, by positivity, ?_⟩
  filter_upwards [hTail] with s hst t ht
  let p := P.reference.background (s,t)
  have hp : p ∈ K := subset_closure (mem_range_self (s,t))
  have hq : a t ∈ K := ha t ht
  have hLp : p ∈ closedBall (0 : Jet) R := mem_closedBall_zero_iff.mpr (hR p hp)
  have hLq : a t ∈ closedBall (0 : Jet) R := mem_closedBall_zero_iff.mpr (hR (a t) hq)
  have hLip : ‖c p - c (a t)‖ ≤ M' * ‖p - a t‖ := by
    rw [← he (hKU' hp), ← he (hKU' hq)]
    exact (convex_closedBall (0 : Jet) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hD.differentiable (by simp) z)
      (fun z hz ↦ (hM z hz).trans (le_max_right _ _)) hLq hLp
  have hRef : fderiv ℝ (fun x : Fibre ↦ H (a t,x)) (0 : Fibre) =
      (fderiv ℝ H (a t,(0 : Fibre))).comp (ContinuousLinearMap.inr ℝ Jet Fibre) := by
    have hx : (a t,(0 : Fibre)) ∈ U := ⟨P.reference.background_mem hq, mem_ball_self P.reference.tube.radius_pos⟩
    have hd := ((hH.differentiableOn (by simp) _ hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hf : HasFDerivAt (fun x : Fibre ↦ (a t,x))
        (ContinuousLinearMap.inr ℝ Jet Fibre) (0 : Fibre) := by
      let ι : Fibre →L[ℝ] Jet × Fibre := ContinuousLinearMap.inr ℝ Jet Fibre
      have h : HasFDerivAt
          (fun x : Fibre ↦ ι x + (a t, (0 : Fibre))) ι (0 : Fibre) :=
        (hasFDerivAt_add_const_iff (𝕜 := ℝ) (f := fun x : Fibre ↦ ι x)
          (f' := ι) (x := (0 : Fibre)) (a t, (0 : Fibre))).2
          (ι.hasFDerivAt (x := (0 : Fibre)))
      simpa [ι] using h
    exact (hd.comp (0 : Fibre) hf).fderiv
  rw [P.statePotential_readout, hRef]
  change ‖(c p).1 - (c (a t)).1‖ + ‖(c p).2 - (c (a t)).2‖ ≤ _
  have hM' : 0 ≤ M' := le_max_left _ _
  have H := hLip.trans (mul_le_mul_of_nonneg_left (hst t ht) hM')
  exact (add_le_add ((norm_fst_le (c p - c (a t))).trans H)
    ((norm_snd_le (c p - c (a t))).trans H)).trans_eq (by ring)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem exactTimeReference
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (out : Bool) (a : ℝ → Jet) (ha : ContDiffOn ℝ ∞ a Width)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail out) (𝓝 0)) {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ᶠ s in tail out, ∀ t ∈ Width, ‖P.reference.background (s,t) - a t‖ ≤ B * ρ s) :
    let J₀ (t : ℝ) : Endo := P.principal (p₀, a t, 0)
    let Z₀ (t : ℝ) : Endo := fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, a t, x)) 0
    ContDiffOn ℝ ∞ J₀ Width ∧ ContDiffOn ℝ ∞ Z₀ Width ∧
      (∃ B' ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
        ‖P.statePrincipal (s,t) - J₀ t‖ + ‖P.statePotential (s,t) - Z₀ t‖ ≤ B' * ρ s) ∧
      ∃ (M : Lp (StateJet →L[ℝ] Fibre) ∞ ν) (Jb Zb : ℝ), 0 ≤ Jb ∧ 0 ≤ Zb ∧
        (∀ t ∈ Width, ‖J₀ t‖ ≤ Jb ∧ ‖Z₀ t‖ ≤ Zb) ∧
        ∀ᵐ z ∂ν, ∀ q : StateJet, M z q = q.2.1 + J₀ z.2 q.2.2 + Z₀ z.2 q.1 := by
  let J₀ (t : ℝ) : Endo := P.principal (p₀, a t, (0 : Fibre))
  let Z₀ (t : ℝ) : Endo := fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, a t, x)) (0 : Fibre)
  let G (q : Jet × Fibre) : Endo := P.principal (p₀,q)
  let H (q : Jet × Fibre) : Fibre := P.zeroth (p₀,q)
  let U := P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius
  have hU : IsOpen U := P.reference.backgroundDomain_open.prod isOpen_ball
  obtain ⟨hDom,hRate⟩ := P.stateCoefficient_limit_of_fullBackground out a hρ hB hTail
  have hf : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (a t,(0 : Fibre))) Width := ha.prodMk contDiffOn_const
  have hInto : MapsTo (fun t : ℝ ↦ (a t,(0 : Fibre))) Width U :=
    fun t ht ↦ ⟨P.reference.background_mem (hDom t ht),mem_ball_self P.reference.tube.radius_pos⟩
  have hG := contDiffOn_coeff_freeze p₀ P.principal_smooth
  have hH := contDiffOn_coeff_freeze p₀ P.zeroth_smooth
  have hJ : ContDiffOn ℝ ∞ J₀ Width := hG.comp hf hInto
  have hZread (t : ℝ) (ht : t ∈ Width) :
      Z₀ t = (fderiv ℝ H (a t,(0 : Fibre))).comp (ContinuousLinearMap.inr ℝ Jet Fibre) := by
    have hD := ((hH.differentiableOn (by simp) _ (hInto ht)).differentiableAt
      (hU.mem_nhds (hInto ht))).hasFDerivAt
    have hx : HasFDerivAt (fun x : Fibre ↦ (a t,x))
        (ContinuousLinearMap.inr ℝ Jet Fibre) (0 : Fibre) := by
      let ι : Fibre →L[ℝ] Jet × Fibre := ContinuousLinearMap.inr ℝ Jet Fibre
      have h : HasFDerivAt
          (fun x : Fibre ↦ ι x + (a t, (0 : Fibre))) ι (0 : Fibre) :=
        (hasFDerivAt_add_const_iff (𝕜 := ℝ) (f := fun x : Fibre ↦ ι x)
          (f' := ι) (x := (0 : Fibre)) (a t, (0 : Fibre))).2
          (ι.hasFDerivAt (x := (0 : Fibre)))
      simpa [ι] using h
    exact (hD.comp (0 : Fibre) hx).fderiv
  have hZ : ContDiffOn ℝ ∞ Z₀ Width := (((hH.fderiv_of_isOpen (m := ∞) hU (by simp)).comp
    hf hInto).clm_comp
      (contDiffOn_const (𝕜 := ℝ) (c := ContinuousLinearMap.inr ℝ Jet Fibre))).congr hZread
  obtain ⟨CJ,hCJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ.continuousOn
  obtain ⟨CZ,hCZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ.continuousOn
  let Jb := max 0 CJ
  let Zb := max 0 CZ
  have hJb (t : ℝ) (ht : t ∈ Width) : ‖J₀ t‖ ≤ Jb := (hCJ t ht).trans (le_max_right _ _)
  have hZb (t : ℝ) (ht : t ∈ Width) : ‖Z₀ t‖ ≤ Zb := (hCZ t ht).trans (le_max_right _ _)
  have hInto' : MapsTo (Prod.snd : Point → ℝ) openStrip Width := fun _ h ↦ Ioo_subset_Icc_self h
  obtain ⟨M,hM⟩ := exists_stripCRJetCoefficient_lp (J₀ ∘ Prod.snd) (Z₀ ∘ Prod.snd)
    (hJ.continuousOn.comp continuous_snd.continuousOn hInto')
    (hZ.continuousOn.comp continuous_snd.continuousOn hInto')
    (fun z hz ↦ hJb z.2 (hInto' hz)) (fun z hz ↦ hZb z.2 (hInto' hz))
  exact ⟨hJ,hZ,hRate,M,Jb,Zb,le_max_left _ _,le_max_left _ _,fun t ht ↦ ⟨hJb t ht,hZb t ht⟩,hM⟩

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
