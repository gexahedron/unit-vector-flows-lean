module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableContinuation
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableConcentration
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualMass
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import all JainFirst.Unconditional.ContinuationBubbles.InteriorNativeMass
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.OpenGraphWindow
import all JainFirst.StripBubble2Separation
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! True smaller-scale original-density concentration in the unbounded
comparable-neck branch. The original time-dependent graph is tame on
its retained compact image, not assumed tame everywhere. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationRemovable ContinuationCentralSmallEnergy
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "P" => ({0} : Set ℂ)ᶜ
local notation "aff" => StableExtraction.planeRescale

private theorem affine_footprint_ball_eq (c x : ℂ) {d : ℝ} (hd : 0 < d) (r : ℝ) :
    StripCompactness.affineFootprint c d (ball x r) = ball (aff c d x) (d*r) := by
  have hh (y : ℂ) : dist (aff c d y) (aff c d x) = d * dist y x := by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖c+d • y-(c+d • x)‖ = _
    rw [show c+d • y-(c+d • x) = d • (y-x) by rw [smul_sub]; abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  unfold StripCompactness.affineFootprint
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    change dist (aff c d y) (aff c d x) < d*r
    rw [hh]
    exact mul_lt_mul_of_pos_left hy hd
  · intro hz
    let y := d⁻¹ • (z-c)
    have hy : aff c d y = z := by
      change c+d • (d⁻¹ • (z-c)) = z
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      abel
    refine ⟨y,?_,hy⟩
    change dist y x < r
    have h := hh y
    rw [hy] at h
    exact lt_of_mul_lt_mul_left (h ▸ Metric.mem_ball.1 hz) hd.le

/-- Unbounded derivatives on a puncture-free compact window produce an
original-energy charge in a true o(comparable scale) ball. The centres
have a nonzero finite position in the actual comparable chart. -/
theorem exists_native_comparable_smaller_charge_of_unbounded
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hAK : (A ×ˢ K).Nonempty)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ P →
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) T (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n))
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    {S : Set ℂ} (hS : IsCompact S) (hSP : S ⊆ P)
    (hBad : ¬∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ S,
      ‖fderiv ℝ (e ∘ (fixedPhysicalGraph (v n) ∘ L) ∘ aff (c n) (d n)) z‖ ≤ C) :
    ∃ δ > 0, ∃ (σ : ℕ → ℕ) (q : ℂ) (y : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono σ ∧ q ∈ S ∧ (∀ n, y n ∈ S) ∧ Tendsto y atTop (𝓝 q) ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        δ ≤ ∫ z in ball (aff (c (σ n)) (d (σ n)) (y n)) (d (σ n)*r n), g (σ n) z) := by
  let J := continuationPhysicalGraphACS hω.2 D
  let Kgraph := A ×ˢ K
  obtain ⟨co,hco,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph form J
    (physicalGraph_horizontal hω.2 D) (physicalGraph_vertical_tame hω.2 D) (hA.prod hK)
  obtain ⟨k,hk⟩ := hAK
  let base : U := ⟨k,hKU hk⟩
  let Ω : SmoothTwoForm IG (R2 × M) := (graphPlaneForm co hco.ne').prod form
  let ΩU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JU := restrictGraphStructure J U
  have hJU : ΩU.Tames JU := restrictGraphStructure_tame U (fun x hx a ha ↦ hTame x hx a ha)
  let eU : U → W := e ∘ Subtype.val
  have heU : IsEmbedding eU := he.comp Topology.IsEmbedding.subtypeVal
  have heUS : ContMDiff IG 𝓘(ℝ,W) ∞ eU := heS.comp contMDiff_subtype_val
  let KU : Set U := Subtype.val ⁻¹' Kgraph
  have hKUeq : Subtype.val '' KU = Kgraph := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro hz; exact ⟨⟨z,hKU hz⟩,hz,rfl⟩
  have hKUc : IsCompact KU := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hKUeq ▸ hA.prod hK)
  obtain ⟨_,_,C,hC,hPair⟩ := exists_interior_tame_graph_native_pairing_equiv D Ω J U
    (fun x hx a ha ↦ hTame x hx a ha) hKUc
  let a (n : ℕ) := aff (c n) (d n)
  let raw (n : ℕ) := (fixedPhysicalGraph (v n) ∘ L) ∘ a n
  let O (n : ℕ) := (L ∘ a n) ⁻¹' V n
  let wR (n : ℕ) := openGraphLift U base (fixedPhysicalGraph (v n))
  let w0 (n : ℕ) := wR n ∘ L
  let w (n : ℕ) := w0 n ∘ a n
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hA' (n : ℕ) : ContDiff ℝ ∞ (a n) := by
    change ContDiff ℝ ∞ (fun z : ℂ ↦ c n+d n • z)
    fun_prop
  have hO (n : ℕ) : IsOpen (O n) :=
    (hV n).preimage (Complex.equivRealProdCLM.continuous.comp (hA' n).continuous)
  have hvU (n : ℕ) : MapsTo (fixedPhysicalGraph (v n)) (V n) U :=
    fun z hz ↦ hKU ⟨hVA n hz,hvK n hz⟩
  have hwR (n : ℕ) : ContMDiffOn IR IG ∞ (wR n) (V n) :=
    openGraphLift_smooth_on U base (contMDiff_id.contMDiffOn.prodMk (hv n)) (hvU n)
  have hw0 (n : ℕ) : ContMDiffOn IC IG ∞ (w0 n) (L ⁻¹' V n) :=
    (hwR n).comp hL.contMDiffOn (fun _ hz ↦ hz)
  have hw (n : ℕ) : ContMDiffOn IC IG ∞ (w n) (O n) :=
    (hw0 n).comp (hA' n).contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have hVlift (n : ℕ) (z : ℂ) (hz : z ∈ O n) : (w n z : R2 × M) = raw n z :=
    openGraphLift_read U base (fixedPhysicalGraph (v n)) (hvU n hz)
  have hwK (n : ℕ) : MapsTo (w n) (O n) KU := by
    intro z hz
    change (w n z : R2 × M) ∈ Kgraph
    rw [hVlift n z hz]
    exact ⟨hVA n hz,hvK n hz⟩
  have hwCR (n : ℕ) (z : ℂ) (hz : z ∈ O n) : mfderiv IC IG (w n) z Complex.I =
      JU (w n z) (mfderiv IC IG (w n) z (1 : ℂ)) := by
    let N := L ⁻¹' V n
    have hN : IsOpen N := (hV n).preimage Complex.equivRealProdCLM.continuous
    refine comparable_graph_equation_affine hN (hw0 n) ?_ (c n) (d n) hz
    intro y hy
    have hd := ((hv n).contMDiffAt ((hV n).mem_nhds hy)).mdifferentiableAt (by simp)
    have hwD := ((hwR n).contMDiffAt ((hV n).mem_nhds hy)).mdifferentiableAt (by simp)
    have hMem : ∀ᶠ z in 𝓝 (L y), fixedPhysicalGraph (v n) z ∈ U :=
      Filter.mem_of_superset ((hV n).mem_nhds hy) (fun z hz ↦ hvU n hz)
    exact complexify_graph_CR hwD (openGraphLift_preserves_graph_equation U base hMem
      (local_physical_graph_equation hω.2 hd (hEq n _ hy)))
  have hBadU : ¬∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ S, ‖fderiv ℝ (eU ∘ w n) z‖ ≤ C := by
    rintro ⟨B,hB⟩
    apply hBad
    refine ⟨B,?_⟩
    filter_upwards [hB,hExhaust S hS hSP] with n hn hn' z hz
    have heq : eU ∘ w n =ᶠ[𝓝 z] e ∘ raw n :=
      eventually_of_mem ((hO n).mem_nhds (hn' hz)) (fun y hy ↦ congrArg e (hVlift n y hy))
    change ‖fderiv ℝ (e ∘ raw n) z‖ ≤ B
    rw [← heq.fderiv_eq]
    exact hn z hz
  obtain ⟨θ,hθ,σ,q,y,r,hσ,hq,hy,hY,hr,hR,hCharge⟩ :=
    exists_interior_comparable_smaller_area_concentration hJU heU heUS hKUc
      isClosed_singleton.isOpen_compl hS hSP hO hExhaust
      (fun n ↦ (hw n).of_le (by simp)) hwK hwCR hBadU
  have hPoint (n : ℕ) (z : ℂ) (hz : z ∈ O n) :
      boundaryAreaDensity ΩU (w n) univ z ≤ C * (d n^2 * (1+g n (a n z))) := by
    have hVD := ((hv n).contMDiffAt ((hV n).mem_nhds hz)).mdifferentiableAt (by simp)
    have hRec : (Subtype.val : U → R2 × M) ∘ w n =ᶠ[𝓝 z] raw n :=
      eventually_of_mem ((hO n).mem_nhds hz) (fun y hy ↦ hVlift n y hy)
    have ht : mfderiv IC IG (w n) z (1:ℂ) = mfderiv IC IG (raw n) z (1:ℂ) := by
      have h := DFunLike.congr_fun (hRec.mfderiv_eq (I:=IC) (I':=IG)) (1:ℂ)
      erw [Manifold.mfderiv_subtype_val_comp_apply] at h
      exact h
    have hRaw0 : MDifferentiableAt IC IG (fixedPhysicalGraph (v n) ∘ L) (a n z) :=
      (mdifferentiableAt_id.prodMk hVD).comp (a n z) (hL.mdifferentiableAt (by simp))
    let T0 : R2 × E := ((1,0),mfderiv IR I (v n) (L (a n z)) (1,0))
    have htQ :
        Manifold.tangentSpaceOpenEquiv (I:=IG) (w n z) (mfderiv IC IG (w n) z (1:ℂ)) = d n • T0 := by
      erw [Manifold.tangentSpaceOpenEquiv_apply,ht]
      rw [show raw n = (fixedPhysicalGraph (v n) ∘ L) ∘ aff (c n) (d n) from rfl,
        mfderiv_interior_planeRescale hRaw0,mfderiv_fixedPhysicalGraph_complex hVD]
      rfl
    have h := (hPair (w n z) (hwK n hz) (mfderiv IC IG (w n) z (1:ℂ))).2
    -- Express both horizontal and physical terms in the same true scaled tangent.
    have hQ :
        let t := Manifold.tangentSpaceOpenEquiv (I:=IG) (w n z) (mfderiv IC IG (w n) z (1:ℂ))
        (t.1.1^2+t.1.2^2) + form.eval₂ (w n z : R2 × M).2 t.2
          (D.complexStructure.tangentEndomorphism (w n z : R2 × M) t.2) =
        d n^2*(1+g n (a n z)) := by
      dsimp only
      rw [htQ]
      have hK := hVlift n z hz
      change (w n z : R2 × M) = (L (a n z), v n (L (a n z))) at hK
      have hzV : L (a n z) ∈ V n := hz
      rw [show g n (a n z) = localContinuationDensity D (v n) (L (a n z)) from hRead n _ hzV,
        localContinuationDensity,hEq n (L (a n z)) hzV]
      let u := mfderiv IR I (v n) (L (a n z)) (1,0)
      change ((d n * 1)^2+(d n * 0)^2) + form.eval₂ (w n z : R2 × M).2 (d n • u)
        (D.complexStructure.tangentEndomorphism (w n z : R2 × M) (d n • u)) =
        d n^2*(1+form.eval₂ (v n (L (a n z))) u
          (D.complexStructure.tangentEndomorphism (L (a n z),v n (L (a n z))) u))
      have hv' : form.eval₂ (w n z : R2 × M).2 (d n • u)
          (D.complexStructure.tangentEndomorphism (w n z : R2 × M) (d n • u)) =
        form.eval₂ (v n (L (a n z))) (d n • u)
          (D.complexStructure.tangentEndomorphism (L (a n z),v n (L (a n z))) (d n • u)) :=
        congrArg (fun k : R2 × M ↦ form.eval₂ k.2 (d n • (u:E))
          (D.complexStructure.tangentEndomorphism k (d n • (u:E)))) hK
      rw [hv']
      simp only [← SmoothForm.bilinFormAt_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_one,mul_zero]
      ring
    dsimp only at hQ h
    rw [hQ] at h
    rw [boundaryAreaDensity,mfderivWithin_univ,hwCR n z hz]
    exact h
  refine ⟨θ/(2*C),div_pos hθ (by positivity),σ,q,y,r,hσ,hq,hy,hY,hr,hR,?_⟩
  have hD : Tendsto (fun n ↦ (d (σ n))^2 * Real.pi) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,Function.comp_def] using
      (((hd0.comp hσ.tendsto_atTop).pow 2).mul_const Real.pi)
  filter_upwards [hCharge,hR.eventually (gt_mem_nhds one_pos),
    hD.eventually (gt_mem_nhds (show 0 < θ/(2*C) by positivity))] with n hn hr' hSmall
  let B := ball (y n) (r n)
  let a₀ := a (σ n)
  let F := boundaryAreaDensity ΩU (w (σ n)) univ
  have hBO : B ⊆ O (σ n) := ball_subset_closedBall.trans hn.1
  have hCT : IsCompact (closedBall (y n) (r n)) := isCompact_closedBall _ _
  have hIntF : IntegrableOn F B := by
    refine (ContinuousOn.integrableOn_compact hCT ?_).mono_set ball_subset_closedBall
    refine ((StableExtraction.continuousOn_boundaryAreaDensity ΩU (hO _).uniqueDiffOn
      ((hw _).of_le (by simp))).mono hn.1).congr ?_
    intro z hz
    change boundaryAreaDensity ΩU (w (σ n)) univ z = boundaryAreaDensity ΩU (w (σ n)) (O (σ n)) z
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds ((hO _).mem_nhds (hn.1 hz))]
  have haMeas : Measurable a₀ := (hA' (σ n)).continuous.measurable
  have hMap : Measure.map a₀ volume =
      ENNReal.ofReal |((d (σ n)) ^ Module.finrank ℝ ℂ)⁻¹| • (volume : Measure ℂ) := by
    ext Y hY
    rw [Measure.map_apply haMeas hY,smul_apply]
    exact Measure.addHaar_preimage_add_smul volume (c (σ n)) (hd (σ n)).ne' Y
  have hIntP : Integrable (fun z ↦ g (σ n) (a₀ z)) := by
    apply Integrable.comp_measurable _ haMeas
    rw [hMap]
    exact (hg (σ n)).smul_measure ENNReal.ofReal_ne_top
  have hOne : IntegrableOn (fun _ : ℂ ↦ (1:ℝ)) B := integrableOn_const
    ((measure_mono (ball_subset_closedBall : B ⊆ _)).trans_lt hCT.measure_lt_top).ne
  have hSum : IntegrableOn (fun z ↦ 1+g (σ n) (a₀ z)) B := hOne.add hIntP.integrableOn
  have hI := setIntegral_mono_on hIntF ((hSum.const_mul ((d (σ n))^2)).const_mul C)
    measurableSet_ball (fun z hz ↦ hPoint (σ n) z (hBO hz))
  rw [integral_const_mul,integral_const_mul,integral_add hOne hIntP.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one] at hI
  have hVπ : volume.real B ≤ Real.pi := by
    have hB : volume.real B = (r n)^2 * Real.pi := by
      rw [show B = ball (y n) (r n) from rfl,measureReal_def,Complex.volume_ball,
        ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (hr n).le]
      simp
    rw [hB]
    conv_rhs => rw [← one_mul Real.pi]
    gcongr
    nlinarith [mul_nonneg (show 0 ≤ 1-r n by linarith) (show 0 ≤ 1+r n by linarith [hr n])]
  have hEqInt := StripCompactness.integral_affineFootprint (K:=B) measurableSet_ball
    (c (σ n)) (hd (σ n)).ne' (g (σ n))
  rw [affine_footprint_ball_eq _ _ (hd (σ n))] at hEqInt
  change _ = ∫ z in B, (d (σ n))^2 * g (σ n) (a₀ z) at hEqInt
  rw [integral_const_mul] at hEqInt
  have hLe : θ ≤ C * ((d (σ n))^2 * volume.real B +
      ∫ z in ball (aff (c (σ n)) (d (σ n)) (y n)) (d (σ n)*r n), g (σ n) z) := by
    rw [hEqInt,← mul_add]
    exact hn.2.trans hI
  have hVol : (d (σ n))^2 * volume.real B < θ/(2*C) :=
    (mul_le_mul_of_nonneg_left hVπ (sq_nonneg _)).trans_lt hSmall
  have h1 := (div_le_iff₀ hC).2 (hLe.trans_eq (mul_comm _ _))
  linarith [show θ/(2*C) = (θ/C)/2 by ring]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_comparable_smaller_charge_of_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_comparable_smaller_charge_of_unbounded
