module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.CommStrip
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdDisc
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscCommutators
import all JainFirst.DiscSobolev

/-!
# The disc commutators `(1,3)`, `(2,3)` of GZ (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9), with the glued
operator `D₃ = boundaryDbarAddL … 0 = ∂̄` on the closed disc (McDuff–Salamon Theorem C.1.10):

* `gz_cap_commutator_pt`: at an open-disc point, for a cutoff `σ` and a cap datum `S` (frame
  `second = i first`), `σ T_S (∂_s + J ∂_t) a − ∂̄ (forward of σ A) a = −(∂̄σ) A (a₁ / w)`; the principal
  parts cancel EXACTLY by the pointwise conjugation `cap_conj`;
* `(2,3)`: the commutator is the value of the forward transplant of the caps with the coefficient
  `−(∂̄σ) A` (compactly supported in the cap regions), compact by the disc Rellich theorem
  `DiscSobolev.isCompactOperator_valueL`;
* `(1,3)`: the commutator is `−χ T_in (capStripRatio⁻¹ β'(s) x₁)`: the transplant of the zeroth-order
  strip term `−β' · value` (compact by the strip Rellich theorem) by bounded maps (`bodyWriteY0`, the
  write without cutoff, then the body target transport); the `∂̄χ` term vanishes since `χ = 1` near the
  support of `β`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.DiscSobolev
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply stripConstantPrincipal
  stripConstantPrincipal_ae)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Generic: the cap commutator at a point -/

section Generic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ))

theorem contDiff_dbarScalar : ContDiff ℝ ∞ dbarScalar := by
  have h1 : ContDiff ℝ ∞ (fun ℓ : ℂ →L[ℝ] ℝ ↦ ((ℓ 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff
  have h2 : ContDiff ℝ ∞ (fun ℓ : ℂ →L[ℝ] ℝ ↦ ((ℓ I : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.apply ℝ ℝ I).contDiff
  exact contDiff_const.mul (h1.add (contDiff_const.mul h2))

variable {m : ℕ} {S : SobolevData} {dc : Domain m}

/-- **The cap commutator at a point**: the principal parts cancel by `cap_conj`, only the value term of
the cutoff derivative remains. -/
theorem gz_cap_commutator_pt (hS : S.Valid dc) (hsec : ∀ w, S.second w = Complex.I * S.first w)
    {J : V →L[ℝ] V} (hA : ∀ v, A (J v) = Complex.I • A v) {σ : ℂ → ℝ} {w : ℂ}
    (hw : w ∈ Floer.openDisc) (hσd : DifferentiableAt ℝ σ w) (a : V × V × V) :
    σ w • capTargetOf S A w (a.2.1 + J a.2.2) -
      conjWirtingerPartL (discForwardDeriv S dc (fun y ↦ σ y • (A : V →L[ℝ] (Fin rk → ℂ))) w a) =
      -(dbarScalar (fderiv ℝ σ w) • (A : V →L[ℝ] (Fin rk → ℂ)) ((S.weight w)⁻¹ • a.1)) := by
  have hwS : w ∈ dc.surface := DiscBoundaryExpansion.openDisc_subset_surface dc hw
  have hns : dc.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc _ hw
  have hΦD : fderiv ℝ (fun y ↦ σ y • (A : V →L[ℝ] (Fin rk → ℂ))) w =
      (fderiv ℝ σ w).smulRight (A : V →L[ℝ] (Fin rk → ℂ)) :=
    fderiv_smul_const hσd (A : V →L[ℝ] (Fin rk → ℂ))
  have hrec : S.weight w • ((polygonEuclideanJetCoefficient S w a).1,
      (polygonEuclideanJetCoefficient S w a).2 (S.first w),
      (polygonEuclideanJetCoefficient S w a).2 (S.second w)) = a :=
    weightedSlots_polygonEuclideanJetCoefficient hS hwS a
  have he1 : (polygonEuclideanJetCoefficient S w a).1 = (S.weight w)⁻¹ • a.1 := by
    rw [polygonEuclideanJetCoefficient_apply]
    rfl
  have hdfd : discForwardDeriv S dc (fun y ↦ σ y • (A : V →L[ℝ] (Fin rk → ℂ))) w a =
      σ w • (A : V →L[ℝ] (Fin rk → ℂ)).comp (polygonEuclideanJetCoefficient S w a).2 +
        (fderiv ℝ σ w).smulRight ((A : V →L[ℝ] (Fin rk → ℂ)) (polygonEuclideanJetCoefficient S w a).1) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [discForwardDeriv_apply, fderivWithin_of_mem_nhds hns, hΦD]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply]
    abel_nf
  obtain ⟨ξ, hξd, hξw, hξD⟩ := gz_exists_affine_field w (polygonEuclideanJetCoefficient S w a)
  have hjet : weightedJet S dc ξ w = a := by
    rw [weightedJet, fderivWithin_of_mem_nhds hns, hξw, hξD]
    exact hrec
  have hconj := cap_conj A hS hsec hA hw hξd
  have hfd : fderiv ℝ (fun y ↦ (A : V →L[ℝ] (Fin rk → ℂ)) (ξ y)) w =
      (A : V →L[ℝ] (Fin rk → ℂ)).comp (polygonEuclideanJetCoefficient S w a).2 := by
    rw [← hξD]
    exact ((A : V →L[ℝ] (Fin rk → ℂ)).hasFDerivAt.comp w hξd.hasFDerivAt).fderiv
  rw [hjet, capSymbol_apply] at hconj
  have hconj' : conjWirtingerPartL ((A : V →L[ℝ] (Fin rk → ℂ)).comp
      (polygonEuclideanJetCoefficient S w a).2) = capTargetOf S A w (a.2.1 + J a.2.2) := by
    rw [← hfd]
    exact hconj
  rw [hdfd, ← he1, map_add (conjWirtingerPartL (E := Fin rk → ℂ)),
    map_smul (conjWirtingerPartL (E := Fin rk → ℂ)), conjWirtingerPartL_smulRight, hconj']
  abel

end Generic

/-! ### The body write without cutoff (targets) -/

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R
local notation "Γ₁" => R.chartCoordinate (AffineEndRadiiCaps.firstInput hn)

section Write0

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L δ : ℝ} (hL : 3 ≤ L) (hδ : 0 ≤ δ)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀ : Perturbation (form := form) (inputCapDomain d))

local notation "Kc" => capPerturbation K₀ (shiftedInputCapEnd R i₁ (L + 1))
local notation "Sc" => inputCapSobolevData R i₁ L δ
local notation "S'" => shiftedInputCapData R i₁ L δ (L + 1)
local notation "Gc" => CapDisplacement.endInverse (shiftedInputCapDisplacement R i₁ (L + 1))

include hL hδ in
/-- **The write of strip targets into the input cap carrier without cutoff** (on the end image
`s < L + 1`, with the weight ratio). -/
@[expose] def bodyWriteY0 : StripLp (E := V) 4 →L[ℝ] inputCapY (V := V) R i₁ L δ :=
  (Lp.operatorMultiplication 4 ((memLp_inputCapRatioInvV R i₁ (body_hρ hL) zero_le_one).toLp _)).comp
    ((writeEndLp (Kc) (shiftedInputCapData_valid' R i₁ (δ := δ) (by linarith))
      (shiftedInputCapData_cylindrical' R i₁ (δ := δ) K₀) 0 4 (Gc).toFun
      (shiftedInputCapInverse_continuousOn R i₁ K₀) (Gc).inv).comp
      ((Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (L + 1)).toLp _)).comp
        (translateLp (E := V) (L + 1) 4).toLinearIsometry.toContinuousLinearMap))

include hL hδ in
theorem bodyWriteY0_ae (y : StripLp (E := V) 4) :
    (bodyWriteY0 R hL hδ K₀ y : ℂ → V) =ᵐ[(Sc).measure] fun z ↦
      if (Γ₁ z).1 < L + 1 then (capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ • y (Γ₁ z) else 0 := by
  have hS' := shiftedInputCapData_valid' R i₁ (δ := δ) (L := L) (by linarith)
  have hC' := shiftedInputCapData_cylindrical' R i₁ (L := L) (δ := δ) K₀
  set t := translateLp (E := V) (L + 1) 4 y
  set v := Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ (L + 1)).toLp _) t
  set wv := writeEndLp (Kc) hS' hC' 0 4 (Gc).toFun (shiftedInputCapInverse_continuousOn R i₁ K₀) (Gc).inv v
  have hv : ∀ᵐ p ∂μ, (v : Point → V) p = shiftWeight δ (L + 1) p • y (stripShift (L + 1) p) := by
    filter_upwards [opMul_ae (memLp_top_shiftWeight (E := V) hδ (L + 1)) t,
      translateLp_ae (L + 1) 4 y] with p e2 e3
    rw [e2, e3]
    rfl
  have hv' := Caps.ae_endImage_of_ae_strip (Kc) 0 (Gc) hS' hC' hv
  filter_upwards [opMul_ae (memLp_inputCapRatioInvV R i₁ (body_hρ hL) zero_le_one) wv,
    writeEndLp_ae (Kc) hS' hC' 0 4 (Gc).toFun (shiftedInputCapInverse_continuousOn R i₁ K₀) (Gc).inv v,
    hv', ae_mem_polygonOpenDisc (Sc)] with z e0 e1 e2 hz
  change (Lp.operatorMultiplication 4 ((memLp_inputCapRatioInvV R i₁ (body_hρ hL) zero_le_one).toLp _)
    wv : ℂ → V) z = _
  rw [e0, e1]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  change z ∈ endImage (shiftedInputCapEnd R i₁ (L + 1)) → _ at e2
  change _ • (endImage (shiftedInputCapEnd R i₁ (L + 1))).indicator _ z = _
  by_cases hE : z ∈ endImage (shiftedInputCapEnd R i₁ (L + 1))
  · obtain ⟨hI, hback, hx⟩ := e2 hE
    change (shiftedInputCapEnd R i₁ (L + 1)).toFun ((Gc).toFun z) = z at hback
    have hpC : (Gc).toFun z ∈ closedStrip := Ioo_subset_Icc_self (endInterior_subset_openStrip 0 hI)
    have hp0 : ((Gc).toFun z).1 < 0 := by
      have := (mem_endInterior_iff.1 hI).1
      simpa using this
    have hz' : z = R.strip i₁ (stripShift (L + 1) ((Gc).toFun z)) := by
      conv_lhs => rw [← hback]
      rw [shiftedInputCapEnd_apply R i₁ (L + 1) hpC]
      rfl
    have hΓ := shiftedInputCap_chartCoordinate R i₁ hI hback
    have hlt : (Γ₁ z).1 < L + 1 := by
      rw [hΓ, stripShift_apply]
      linarith
    rw [indicator_of_mem hE, hx]
    simp only [hlt, ↓reduceIte]
    rw [hΓ, smul_smul]
    have key := inputCapWrite_ratio R i₁ (L := L) (δ := δ) hpC hp0
    rw [← hz'] at key
    rw [← key]
  · rw [indicator_of_notMem hE, smul_zero]
    have hge : L + 1 ≤ (Γ₁ z).1 :=
      le_of_not_gt fun h ↦ hE (mem_endImage_shiftedInputCapEnd R i₁ hz h)
    simp only [not_lt.2 hge, ↓reduceIte]

end Write0

/-! ### The disc commutators -/

section DiscComm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ci co : StripTransverseModel V}
  {γi : CapPath ci.form ci.complexStructure ci.lowerPlane ci.upperPlane}
  {γo : CapPath co.form co.complexStructure co.upperPlane co.lowerPlane}
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  (h : GZHyp R ci co P L L' δ A) {Fam : ℂ → Submodule ℝ V} (hF : GZFam R ci co γi γo P L L' A Fam)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀in : Perturbation (form := form) (inputCapDomain d))
  (K₀out : Perturbation (form := form) (outputCapDomain d hn))

local notation "Sin" => inputCapSobolevData R i₁ L δ
local notation "Sout" => outputCapSobolevData R L' δ
local notation "W" => gzDiscW rk
local notation "B⊤" => boundarySubmodule two_lt_four id (fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ)))

/-- **`D₃`**: the Cauchy–Riemann operator of the glued disc (no zeroth-order term). -/
abbrev gzD₃ : gzX₃ R hF →L[ℝ] gzY₃ rk := boundaryDbarAddL two_lt_four id (gzΛ R hF) 0

omit [FiniteDimensional ℝ V] in
theorem gzD₃_ae (u : gzX₃ R hF) :
    (gzD₃ R hF u : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun z ↦ conjWirtingerPartL (derivativeL (u : W) z) := by
  filter_upwards [boundaryDbarAddL_ae two_lt_four id (gzΛ R hF) 0 u, dbarL_ae' (u : W),
    Lp.coeFn_zero ((Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ)) ∞ discMeasure] with z h1 h2 h3
  rw [h1, h2, h3]
  simp

theorem gzSigma_fderivWithin_zero {k : Fin (n + 1)} {m : ℕ} {dc : Domain m} {z : ℂ}
    (hz : z ∉ capRegionOf R (gzRho n) k) :
    fderivWithin ℝ (capCutoffOf R (gzRho n) k) dc.surface z = 0 := by
  have hcl : IsClosed (capRegionOf R (gzRho n) k) := (isCompact_capRegionOf (fun _ ↦ one_pos) k).isClosed
  have hev : capCutoffOf R (gzRho n) k =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hcl.isOpen_compl.mem_nhds hz] with y hy
    exact capCutoffOf_eq_zero_of_not_mem hy
  rw [(hev.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hev.self_of_nhds, fderivWithin_const_apply]

/-- The value coefficient `−(∂̄σ) A` of a cap cutoff. -/
abbrev gzCapCoeff (k : Fin (n + 1)) {m : ℕ} (dc : Domain m) (z : ℂ) : V →L[ℝ] (Fin rk → ℂ) :=
  (-dbarScalar (fderivWithin ℝ (capCutoffOf R (gzRho n) k) dc.surface z)) • (A : V →L[ℝ] (Fin rk → ℂ))

omit [FiniteDimensional ℝ V] in
theorem contDiffOn_gzCapCoeff (k : Fin (n + 1)) {m : ℕ} (dc : Domain m) :
    ContDiffOn ℝ ∞ (gzCapCoeff R (A := A) k dc) dc.surface := by
  have hσ : ContDiffOn ℝ ∞ (capCutoffOf R (gzRho n) k) dc.surface :=
    (contDiffOn_capCutoffOf (fun _ ↦ one_pos) k).mono (surface_subset_closedBall' dc)
  have hd := hσ.fderivWithin dc.uniqueDiffOn_surface (m := ∞) (by simp)
  exact ((contDiff_dbarScalar.comp_contDiffOn hd).neg).smul contDiffOn_const

include h in
theorem exists_gzInWide : ∃ T : inputCapW R γi i₁ L δ →L[ℝ] B⊤, ∀ v,
    valueL ((T v : B⊤) : W) =ᵐ[discMeasure] fun z ↦
      discForwardValue (Sin) (gzCapCoeff R (A := A) i₁ (inputCapDomain d)) z (v.val z) := by
  obtain ⟨T, hT, -⟩ := exists_discForward (F := inputCapPlanes R γi i₁ L) (gzSin_valid R h)
    (contDiffOn_gzCapCoeff R (A := A) i₁ (inputCapDomain d))
    (isCompact_capRegionOf (R := R) (ρ := gzRho n) (fun _ ↦ one_pos) i₁) (capRegion_subset_inputCap R)
    (fun z hz ↦ by simp [gzCapCoeff, gzSigma_fderivWithin_zero R hz]) two_lt_four
    (Λ := fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ))) (fun _ _ _ _ _ ↦ Submodule.mem_top)
  exact ⟨T, hT⟩

include h in
theorem exists_gzOutWide : ∃ T : outputCapW R γo L' δ →L[ℝ] B⊤, ∀ v,
    valueL ((T v : B⊤) : W) =ᵐ[discMeasure] fun z ↦
      discForwardValue (Sout) (gzCapCoeff R (A := A) 0 (outputCapDomain d hn)) z (v.val z) := by
  obtain ⟨T, hT, -⟩ := exists_discForward (F := outputCapPlanes R γo L') (gzSout_valid R h)
    (contDiffOn_gzCapCoeff R (A := A) 0 (outputCapDomain d hn))
    (isCompact_capRegionOf (R := R) (ρ := gzRho n) (fun _ ↦ one_pos) 0) (capRegion_subset_outputCap R)
    (fun z hz ↦ by simp [gzCapCoeff, gzSigma_fderivWithin_zero R hz]) two_lt_four
    (Λ := fun _ : Circle ↦ (⊤ : Submodule ℝ (Fin rk → ℂ))) (fun _ _ _ _ _ ↦ Submodule.mem_top)
  exact ⟨T, hT⟩

include h in
/-- **The commutator `(2,3)` is compact**: it is the value of the forward transplants of the caps with the
coefficients `−(∂̄σ) A`, compact by the disc Rellich theorem. -/
theorem gzCommutator₂₃_isCompact :
    IsCompactOperator ((gzA₂₃Y R h).comp (gzD₂ R γi γo L L' δ) - (gzD₃ R hF).comp (gzA₂₃ R h hF)) := by
  obtain ⟨Ti, hTi⟩ := exists_gzInWide R h (γi := γi)
  obtain ⟨To, hTo⟩ := exists_gzOutWide R h (γo := γo)
  have hacI : discMeasure ≪ (Sin).measure := polygonVolume_absolutelyContinuous (gzSin_valid R h)
  have hacO : discMeasure ≪ (Sout).measure := polygonVolume_absolutelyContinuous (gzSout_valid R h)
  have hA' : ∀ v, A (co.principal 0 v) = Complex.I • A v := fun v ↦ by rw [h.principal_eq]; exact h.hA v
  set Ki : inputCapW R γi i₁ L δ →L[ℝ] gzY₃ rk :=
    (valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))).comp ((B⊤).subtypeL.comp Ti)
  set Ko : outputCapW R γo L' δ →L[ℝ] gzY₃ rk :=
    (valueL (E := Fin rk → ℂ) (p := ((4 : ℝ≥0) : ℝ≥0∞))).comp ((B⊤).subtypeL.comp To)
  have e : (gzA₂₃Y R h).comp (gzD₂ R γi γo L L' δ) - (gzD₃ R hF).comp (gzA₂₃ R h hF) =
      Ki.comp (ContinuousLinearMap.fst ℝ _ _) + Ko.comp (ContinuousLinearMap.snd ℝ _ _) := by
    refine ContinuousLinearMap.ext fun η ↦ Lp.ext ?_
    set ci₀ := capOperator (Sin) (inputCapDomain d) (inputCapPlanes R γi i₁ L) (ci.principal 0)
    set co₀ := capOperator (Sout) (outputCapDomain d hn) (outputCapPlanes R γo L') (co.principal 0)
    change (gzInTgt R h (ci₀ η.1) + gzOutTgt R h (co₀ η.2) -
        gzD₃ R hF (gzInFwd R h hF η.1 + gzOutFwd R h hF η.2) : gzY₃ rk) =ᵐ[discMeasure]
      (Ki η.1 + Ko η.2 : gzY₃ rk)
    have hder : (derivativeL ((gzInFwd R h hF η.1 + gzOutFwd R h hF η.2 : gzX₃ R hF) : W) :
        ℂ → ℂ →L[ℝ] (Fin rk → ℂ)) =ᵐ[discMeasure] fun z ↦
          derivativeL ((gzInFwd R h hF η.1 : gzX₃ R hF) : W) z +
            derivativeL ((gzOutFwd R h hF η.2 : gzX₃ R hF) : W) z := by
      rw [Submodule.coe_add, map_add]
      exact Lp.coeFn_add _ _
    filter_upwards [Lp.coeFn_sub (gzInTgt R h (ci₀ η.1) + gzOutTgt R h (co₀ η.2))
        (gzD₃ R hF (gzInFwd R h hF η.1 + gzOutFwd R h hF η.2)),
      Lp.coeFn_add (gzInTgt R h (ci₀ η.1)) (gzOutTgt R h (co₀ η.2)),
      gzInTgt_ae R h (ci₀ η.1), gzOutTgt_ae R h (co₀ η.2),
      (hacI.ae_eq (capOperator_ae (ci.principal 0) η.1) : (ci₀ η.1 : ℂ → V) =ᵐ[discMeasure] _),
      (hacO.ae_eq (capOperator_ae (co.principal 0) η.2) : (co₀ η.2 : ℂ → V) =ᵐ[discMeasure] _),
      gzD₃_ae R hF (gzInFwd R h hF η.1 + gzOutFwd R h hF η.2), hder,
      gzInFwd_deriv R h hF η.1, gzOutFwd_deriv R h hF η.2, Lp.coeFn_add (Ki η.1) (Ko η.2),
      hTi η.1, hTo η.2, ae_restrict_mem isOpen_ball.measurableSet]
      with z e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 hz
    simp only [e0, Pi.sub_apply, e1, Pi.add_apply, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    change _ = valueL ((Ti η.1 : B⊤) : W) z + valueL ((To η.2 : B⊤) : W) z
    rw [e11, e12, discForwardValue_eq, discForwardValue_eq, smul_apply, smul_apply,
      fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc _ hz),
      fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc _ hz),
      map_add (conjWirtingerPartL (E := Fin rk → ℂ))]
    have pi := gz_cap_commutator_pt A (gzSin_valid R h) (inputCapSobolevData_second R i₁ L δ) h.hA hz
      (differentiableAt_gzSigmaIn R hz) (η.1.val z)
    have po := gz_cap_commutator_pt A (gzSout_valid R h) (outputCapSobolevData_second R L' δ) hA' hz
      (differentiableAt_gzSigmaOut R hz) (η.2.val z)
    linear_combination (norm := module) pi + po
  rw [e]
  exact ((isCompactOperator_valueL.comp_clm _).comp_clm _).add
    ((isCompactOperator_valueL.comp_clm _).comp_clm _)

/-! #### `(1,3)` -/

theorem gzBody_deriv_supp (s : ℝ) (hs : s ∉ Icc (-2 - τ) 2) : deriv (gzBody τ) s = 0 :=
  deriv_eq_zero_of_const (fun t ht ↦ by rw [gzBody_of_le ht, gzBody_of_le le_rfl])
    (fun t ht ↦ by rw [gzBody_of_ge ht, gzBody_of_ge le_rfl]) hs

include h in
/-- **The `(1,3)` commutator at a point.** -/
theorem gz_comm13_pt {z : ℂ} (hz : z ∈ Floer.openDisc) (r : ℝ) (j : V × V × V) :
    gzChi R z • capTargetOf (Sin) A z (r⁻¹ • (gzBody τ (Γ₁ z).1 • (j.2.1 + ci.principal 0 j.2.2))) -
      conjWirtingerPartL (discForwardDeriv (Sin) (inputCapDomain d) (gzBodyField R (A := A)) z
        (r⁻¹ • stripFibreJetField (sframe (gzBody τ)) (Γ₁ z) j)) =
      gzChi R z • capTargetOf (Sin) A z (r⁻¹ • ((-deriv (gzBody τ) (Γ₁ z).1) • j.1)) := by
  set bw := r⁻¹ • stripFibreJetField (sframe (V := V) (gzBody τ)) (Γ₁ z) j with hbw
  have hpt := gz_cap_commutator_pt A (gzSin_valid R h) (inputCapSobolevData_second R i₁ L δ) h.hA hz
    (differentiableAt_gzChi R hz) bw
  have hz0 : dbarScalar (fderiv ℝ (gzChi R) z) • (A : V →L[ℝ] (Fin rk → ℂ)) (((Sin).weight z)⁻¹ • bw.1) = 0 := by
    by_cases hβ : gzBody τ (Γ₁ z).1 = 0
    · have : bw.1 = 0 := by
        rw [hbw, Prod.smul_fst, sframe_jet_fst (contDiff_gzBody τ), hβ, zero_smul, smul_zero]
      rw [this, smul_zero, map_zero, smul_zero]
    · have hs : -2 - τ < (Γ₁ z).1 := lt_of_not_ge fun h' ↦ hβ (gzBody_of_le h')
      have h3 : R.endDepth 0 z < 3 := by
        rw [endDepth_zero_eq R (openDisc_subset_pairSurface hz)]
        linarith
      rw [(gzChi_eventually_one R hz h3).fderiv_eq, fderiv_const_apply, dbarScalar_zero, zero_smul]
  have hc : conjWirtingerPartL (discForwardDeriv (Sin) (inputCapDomain d) (gzBodyField R (A := A)) z bw) =
      gzChi R z • capTargetOf (Sin) A z (bw.2.1 + ci.principal 0 bw.2.2) := by
    have := hpt
    rw [hz0, neg_zero, sub_eq_zero] at this
    exact this.symm
  rw [hc, hbw]
  simp only [Prod.smul_fst, Prod.smul_snd, sframe_jet (contDiff_gzBody τ), map_add, map_smul, smul_add]
  module

include h in
/-- **The commutator `(1,3)` is compact**: it is the transplant of the compact strip term `−β' · value` by
bounded maps. -/
theorem gzCommutator₁₃_isCompact :
    IsCompactOperator ((gzA₁₃Y R h K₀in).comp (gzD₁ ci δ P) - (gzD₃ R hF).comp (gzA₁₃ R h hF K₀in)) := by
  set J := ci.principal 0
  have hacI : discMeasure ≪ (Sin).measure := polygonVolume_absolutelyContinuous (gzSin_valid R h)
  have hB := memLp_top_valueCoeff (V := V) (contDiff_gzBody τ) (gzBody_deriv_supp R)
  obtain ⟨εB, hεB, hlimB, htB⟩ := valueCoeff_tail (V := V) (contDiff_gzBody τ) (gzBody_deriv_supp R)
  have hK := isCompactOperator_stripGrowingValue_mul_of_vanishing δ h.hδ P (p := 4) (by norm_num)
    (hB.1.toLp _) εB hεB hlimB htB
  set K₃ : StripW1p δ P 4 →L[ℝ] StripLp (E := V) 4 :=
    (Lp.operatorMultiplication 4 (hB.1.toLp _)).comp (stripGrowingValueL δ P 4)
  have hK' : IsCompactOperator K₃ := hK
  have e : (gzA₁₃Y R h K₀in).comp (gzD₁ ci δ P) - (gzD₃ R hF).comp (gzA₁₃ R h hF K₀in) =
      (gzBodyTgt R h).comp ((bodyWriteY0 R h.hL h.hδ K₀in).comp K₃) := by
    refine ContinuousLinearMap.ext fun x ↦ Lp.ext ?_
    change (gzBodyTgt R h (bodyWriteY (V := V) R h.hL h.hδ K₀in (stripConstantPrincipal J δ P 4 x)) -
        gzD₃ R hF (gzBodyFwd R h hF (gzBodyWrite R h hF K₀in x)) : gzY₃ rk) =ᵐ[discMeasure]
      gzBodyTgt R h (bodyWriteY0 R h.hL h.hδ K₀in (K₃ x))
    have hS := ae_inputCap_of_ae_strip R i₁ (δ := δ) (h.hρ R) zero_le_one K₀in
      ((stripConstantPrincipal_ae J δ P 4 x).and
        ((opMul_ae hB.1 (stripGrowingValueL δ P 4 x)).and (stripGrowingValueL_ae δ P 4 x)))
    filter_upwards [Lp.coeFn_sub
        (gzBodyTgt R h (bodyWriteY (V := V) R h.hL h.hδ K₀in (stripConstantPrincipal J δ P 4 x)))
        (gzD₃ R hF (gzBodyFwd R h hF (gzBodyWrite R h hF K₀in x))),
      gzBodyTgt_ae R h (bodyWriteY (V := V) R h.hL h.hδ K₀in (stripConstantPrincipal J δ P 4 x)),
      hacI.ae_eq (bodyWriteY_ae R h.hL h.hδ K₀in (stripConstantPrincipal J δ P 4 x)),
      gzD₃_ae R hF (gzBodyFwd R h hF (gzBodyWrite R h hF K₀in x)),
      gzBodyFwd_deriv R h hF (gzBodyWrite R h hF K₀in x),
      hacI.ae_eq (bodyWrite_ae R (gzF Fam) P (gzF_body R h hF) h.hL h.hδ K₀in x),
      gzBodyTgt_ae R h (bodyWriteY0 R h.hL h.hδ K₀in (K₃ x)),
      hacI.ae_eq (bodyWriteY0_ae R h.hL h.hδ K₀in (K₃ x)), hacI.ae_le hS,
      ae_restrict_mem isOpen_ball.measurableSet] with z e0 e1 e2 e3 e4 e5 e6 e7 e8 hz
    simp only [e0, Pi.sub_apply, e1, e2, e3, e4, e5, e6, e7]
    by_cases hlt : (Γ₁ z).1 < L + 1
    · obtain ⟨-, f1, f2, f3⟩ := e8 hlt
      simp only [hlt, ↓reduceIte]
      rw [f1]
      change _ = gzChi R z • capTargetOf (Sin) A z ((capStripRatio R i₁ (L := L) (δ := δ) (Γ₁ z))⁻¹ •
        ((Lp.operatorMultiplication 4 (hB.1.toLp _) (stripGrowingValueL δ P 4 x) : Point → V) (Γ₁ z)))
      rw [f2, f3, smul_apply, ContinuousLinearMap.id_apply]
      exact gz_comm13_pt R h hz _ _
    · have hge : 2 < (Γ₁ z).1 := by linarith [h.hL, not_lt.1 hlt]
      simp only [hlt, ↓reduceIte]
      rw [gzBody_of_ge hge.le, sframe_gzBody_jet_eq_zero (V := V) hge]
      simp
  rw [e]
  exact (hK'.clm_comp (bodyWriteY0 R h.hL h.hδ K₀in)).clm_comp (gzBodyTgt R h)

end DiscComm

end JainFirst.Unconditional.Polygon.Caps.Degree
