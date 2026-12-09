module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassArea
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableContinuation
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualMass
public import JainFirst.StripBubble2Separation
import all JainFirst.Unconditional.ContinuationBubbles.InteriorNativeMass
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.OpenGraphWindow
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A native interior lens can bypass a finite set of already represented
old intrusive bubbles. Original mass is controlled only in clean compact
windows. The old bubbles are not charged to the bypass. -/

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
local notation "aff" => StableExtraction.planeRescale

/-- On actual rescaled continuation graphs, vanishing original energy on
all clean fixed compact windows makes all clean lens values agree on
one strict subsequence, with a common physical value in the retained
compact target. The true graph's horizontal area vanishes separately. -/
theorem exists_common_native_interior_neck_bypass_value
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p₀ : M} (hp₀ : p₀ ∈ K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm s))) (hd0 : Tendsto d atTop (𝓝 0))
    (F : Finset ℂ) {x : ℂ} (hx : x ∉ F)
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ (↑F : Set ℂ)ᶜ →
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) T (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n))
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    (hVoid : ∀ T : Set ℂ, IsCompact T → T ⊆ (↑F : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c n) (d n) T, g n z) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (q : M), StrictMono σ ∧ q ∈ K ∧
      ∀ y ∉ F,
        Tendsto (fun n ↦ v (σ n) (L (aff (c (σ n)) (d (σ n)) y))) atTop (𝓝 q) := by
  let J := continuationPhysicalGraphACS hω.2 D
  let Kgraph := A ×ˢ K
  obtain ⟨co,hco,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph form J
    (physicalGraph_horizontal hω.2 D) (physicalGraph_vertical_tame hω.2 D) (hA.prod hK)
  let base : U := ⟨(s,p₀),hKU ⟨hs,hp₀⟩⟩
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
  have hArea (T : Set ℂ) (hT : IsCompact T) (hTF : T ⊆ (↑F : Set ℂ)ᶜ) :
      Tendsto (fun n ↦ ∫ z in T, boundaryAreaDensity ΩU (w n) univ z) atTop (𝓝 0) := by
    have hBound : Tendsto
        (fun n ↦ C*((d n)^2*volume.real T +
          ∫ z in StripCompactness.affineFootprint (c n) (d n) T, g n z)) atTop (𝓝 0) := by
      simpa only [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,mul_zero] using
        (((hd0.pow 2).mul_const (volume.real T)).add (hVoid T hT hTF)).const_mul C
    apply squeeze_zero' ?_ ?_ hBound
    · filter_upwards [hExhaust T hT hTF] with n hn
      apply setIntegral_nonneg hT.measurableSet
      intro z hz
      rw [boundaryAreaDensity,mfderivWithin_univ,hwCR n z (hn hz)]
      by_cases h : mfderiv IC IG (w n) z (1:ℂ) = 0
      · simp [h]
      · exact ((SmoothTwoForm.tames_iff.1 hJU) _ _ h).le
    · filter_upwards [hExhaust T hT hTF] with n hn
      have hIntF : IntegrableOn (boundaryAreaDensity ΩU (w n) univ) T := by
        refine ContinuousOn.integrableOn_compact hT ?_
        refine ((StableExtraction.continuousOn_boundaryAreaDensity ΩU (hO _).uniqueDiffOn
          ((hw _).of_le (by simp))).mono hn).congr ?_
        intro z hz
        rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
          mfderivWithin_of_mem_nhds ((hO n).mem_nhds (hn hz))]
      have haMeas : Measurable (a n) := (hA' n).continuous.measurable
      have hMap : Measure.map (a n) volume =
          ENNReal.ofReal |((d n) ^ Module.finrank ℝ ℂ)⁻¹| • (volume : Measure ℂ) := by
        ext Y hY
        rw [Measure.map_apply haMeas hY,smul_apply]
        exact Measure.addHaar_preimage_add_smul volume (c n) (hd n).ne' Y
      have hIntP : Integrable (fun z ↦ g n (a n z)) := by
        apply Integrable.comp_measurable _ haMeas
        rw [hMap]
        exact (hg n).smul_measure ENNReal.ofReal_ne_top
      have hOne : IntegrableOn (fun _ : ℂ ↦ (1:ℝ)) T := integrableOn_const hT.measure_ne_top
      have hSum : IntegrableOn (fun z ↦ 1+g n (a n z)) T := hOne.add hIntP.integrableOn
      have hI := setIntegral_mono_on hIntF ((hSum.const_mul ((d n)^2)).const_mul C)
        hT.measurableSet (fun z hz ↦ hPoint n z (hn hz))
      rw [integral_const_mul,integral_const_mul,integral_add hOne hIntP.integrableOn,
        setIntegral_const,smul_eq_mul,mul_one,mul_add] at hI
      have hEqInt := StripCompactness.integral_affineFootprint hT.measurableSet (c n) (hd n).ne' (g n)
      change _ = ∫ z in T, (d n)^2 * g n (a n z) at hEqInt
      rw [integral_const_mul] at hEqInt
      rw [← hEqInt] at hI
      exact hI
  have hFD (y : ℂ) (hy : y ∉ F) :
      Tendsto (fun n ↦ dist (e (raw n x)) (e (raw n y))) atTop (𝓝 0) := by
    obtain ⟨T,hT,hTF,hTx,hTy,hTest⟩ :=
      exists_interior_neck_matching_test_avoiding_old_points hJU heU heUS hKUc F hx hy
    have h := hTest hO (fun n ↦ (hw n).of_le (by simp)) hwK hwCR
      (hExhaust T hT hTF) (hArea T hT hTF)
    apply h.congr'
    filter_upwards [hExhaust T hT hTF] with n hn
    change dist (e (w n x : R2 × M)) (e (w n y : R2 × M)) = _
    rw [hVlift n x (hn hTx),hVlift n y (hn hTy)]
  have hxEx := hExhaust {x} isCompact_singleton (by simpa using hx)
  have hxK : ∀ᶠ n in atTop, v n (L (a n x)) ∈ K :=
    hxEx.mono fun n hn ↦ hvK n (hn (mem_singleton x))
  obtain ⟨q,hq,σ,hσ,hX⟩ := hK.tendsto_subseq' hxK.frequently
  have hSource : Tendsto (fun n ↦ L (a (σ n) x)) atTop (𝓝 s) := by
    have h := (Complex.equivRealProdCLM.continuous.tendsto _).comp
      (tendsto_planeAffine c d hc hd0 x)
    simpa only [Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using h.comp hσ.tendsto_atTop
  have hVal0 : Tendsto (fun n ↦ e (raw (σ n) x)) atTop (𝓝 (e (s,q))) :=
    (he.continuous.tendsto (s,q)).comp (hSource.prodMk_nhds hX)
  refine ⟨σ,q,hσ,hq,fun y hy ↦ ?_⟩
  have hD := (hFD y hy).comp hσ.tendsto_atTop
  have hEP : Tendsto (fun n ↦ e (raw (σ n) y)) atTop (𝓝 (e (s,q))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hD.eventually (gt_mem_nhds (half_pos hε)),
      hVal0.eventually (ball_mem_nhds _ (half_pos hε))] with n hn hn'
    change dist (e (raw (σ n) x)) (e (raw (σ n) y)) < ε/2 at hn
    change dist (e (raw (σ n) x)) (e (s,q)) < ε/2 at hn'
    linarith [dist_triangle (e (raw (σ n) y)) (e (raw (σ n) x)) (e (s,q)),
      dist_comm (e (raw (σ n) x)) (e (raw (σ n) y))]
  exact (continuous_snd.tendsto (s,q)).comp (he.isInducing.tendsto_nhds_iff.2 hEP)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_native_interior_neck_bypass_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_native_interior_neck_bypass_value
