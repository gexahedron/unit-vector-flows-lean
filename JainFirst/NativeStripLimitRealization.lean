module

public import JainFirst.NativeStripLimitChords
public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
public import JainFirst.ChordFlowConcentrationDensity
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StableExtraction3Source
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The filled limit as an actual Hamiltonian strip for the same pair

The two straightened endpoint intersections give actual same-Hamiltonian
chords. The forward flow restores the original boundary labels, equation,
native square and exact area. Every interior derivative is proved on the
actual map built from that square.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)
local notation "U" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] {form : SmoothTwoForm I M} (P : StripData form)
  {L₀ L₁ : Set M}

omit [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] in
private theorem complexToStrip_mfderiv {v : ℂ → M} (hv : ContMDiffOn Iℂ I ∞ v complexStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (a : ℝ × ℝ) :
    mfderiv IR I (v ∘ Complex.equivRealProdCLM.symm) z a =
      mfderiv Iℂ I v (Complex.equivRealProdCLM.symm z) (Complex.equivRealProdCLM.symm a) := by
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hd := ((hv.mono (show U ⊆ complexStrip from fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
    (hU.mem_nhds (show Complex.equivRealProdCLM.symm z ∈ U from hz))).mdifferentiableAt (by simp)
  have he : MDifferentiableAt IR Iℂ Complex.equivRealProdCLM.symm z :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff :
      ContMDiff IR Iℂ ∞ Complex.equivRealProdCLM.symm).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hd he, mfderiv_eq_fderiv, Complex.equivRealProdCLM.symm.fderiv]
  rfl

/-- The literal native strip for the original pair, with both recovered
chords and the actual area conserved by undoing the moving frame. -/
theorem exists_hamiltonianStrip_of_straightened_limit
    (hω : form.IsSymplectic) (h₀ : IsCompact L₀) (h₁ : IsClosed L₁)
    (hdisc : IsDiscrete (chordInitialPoints P L₀ L₁))
    {v : ℂ → M} (hv : ContMDiffOn Iℂ I ∞ v complexStrip)
    (hCR : ∀ z ∈ complexStrip,
      mfderivWithin Iℂ I v complexStrip z Complex.I =
        (chordFlowStraightenedData P hω).complexStructure.freezeSmooth z.im (v z)
          (mfderivWithin Iℂ I v complexStrip z (1 : ℂ)))
    (hv₀ : ∀ z : ℂ, z.im = 0 → v z ∈ L₀)
    (hv₁ : ∀ z : ℂ, z.im = 1 → v z ∈ chordFlow P 0 1 ⁻¹' L₁)
    (harea : IntegrableOn (boundaryAreaDensity form v complexStrip) complexStrip)
    (hw : ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (v ((s : ℂ) + t • Complex.I)) (v (s : ℂ)) < ε) :
    ∃ (input output : HamiltonianChord P L₀ L₁) (u : Strip P input output),
      (∀ z ∈ complexStrip, u.complexMap z = chordFlow P 0 z.im (v z)) ∧
      (∀ z ∈ U, u.complexDensity z = boundaryAreaDensity form v complexStrip z) ∧
      u.energy = ∫ z in U, boundaryAreaDensity form v complexStrip z := by
  let D := chordFlowStraightenedData P hω
  have hflow : Continuous (chordFlow P 0 1) :=
    ((chordFlow_contMDiff P hω.isNondegenerate).comp
      ((contMDiff_const (c := (0, 1))).prodMk contMDiff_id)).continuous
  obtain ⟨a, b, V, ha, hb, hV, hV₀, hV₁⟩ := exists_nativeStrip_limit_compactification
    h₀ (h₁.preimage hflow) hdisc hv.continuousOn hv₀ hv₁ hw
  let out := chordOfInitialPoint P hω.isNondegenerate ⟨a, ha⟩
  let inp := chordOfInitialPoint P hω.isNondegenerate ⟨b, hb⟩
  let T (p : ChordInterval × ChordInterval) := chordFlow P 0 p.2 (V p)
  have hTc : Continuous T :=
    (chordFlow_contMDiff P hω.isNondegenerate).continuous.comp
      ((continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk V.continuous)
  let W : C(ChordInterval × ChordInterval, M) := ⟨T, hTc⟩
  have hW₀ (t : ChordInterval) : W (chordStart, t) = out.val t := by
    change chordFlow P 0 t (V (chordStart, t)) = chordFlow P 0 t a
    rw [hV₀]
  have hW₁ (t : ChordInterval) : W (chordFinish, t) = inp.val t := by
    change chordFlow P 0 t (V (chordFinish, t)) = chordFlow P 0 t b
    rw [hV₁]
  have hL (s : ChordInterval) : W (s, chordStart) ∈ L₀ := by
    obtain ⟨p, rfl⟩ := NativeInterface.V2.stripEndHomeomorph.surjective s
    induction p using EReal.rec with
    | bot => rw [NativeInterface.V2.stripEndHomeomorph_bot, hW₀]; exact out.property.1
    | top => rw [NativeInterface.V2.stripEndHomeomorph_top, hW₁]; exact inp.property.1
    | coe r =>
      rw [NativeInterface.V2.stripEndHomeomorph_coe]
      change chordFlow P 0 0 (V (stripParameter r, chordStart)) ∈ L₀
      rw [chordFlow_self, hV]
      exact hv₀ _ rfl
  have hR (s : ChordInterval) : W (s, chordFinish) ∈ L₁ := by
    obtain ⟨p, rfl⟩ := NativeInterface.V2.stripEndHomeomorph.surjective s
    induction p using EReal.rec with
    | bot => rw [NativeInterface.V2.stripEndHomeomorph_bot, hW₀]; exact out.property.2.1
    | top => rw [NativeInterface.V2.stripEndHomeomorph_top, hW₁]; exact inp.property.2.1
    | coe r =>
      rw [NativeInterface.V2.stripEndHomeomorph_coe]
      change chordFlow P 0 1 (V (stripParameter r, chordFinish)) ∈ L₁
      rw [hV]
      exact hv₁ _ rfl
  let F : ℝ × ℝ → M := v ∘ Complex.equivRealProdCLM.symm
  have hW (z : ℝ × ℝ) (hz : z ∈ closedStrip) :
      stripMap W z = chordFlow P 0 z.2 (F z) := by
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    change chordFlow P 0 (chordParameter z.2 : ℝ)
      (V (stripParameter z.1, chordParameter z.2)) = _
    rw [hV, ht]
    rfl
  have hF : ContMDiffOn IR I ∞ F closedStrip := hv.comp
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have hWsm : ContMDiffOn IR I ∞ (stripMap W) closedStrip :=
    ((chordFlow_contMDiff P hω.isNondegenerate).comp_contMDiffOn
      (((contMDiff_const (c := (0 : ℝ))).prodMk contDiff_snd.contMDiff).contMDiffOn.prodMk hF)
      ).congr hW
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hOpenS : openStrip ⊆ closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hRaw (z : ℝ × ℝ) (hz : z ∈ closedStrip) :
      chordFlowRawEnd P (stripMap W) z = F z := by
    rw [chordFlowRawEnd, hW z hz, chordFlow_trans P hω.isNondegenerate, chordFlow_self]
  have hMf (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      mfderiv IR I (chordFlowRawEnd P (stripMap W)) z = mfderiv IR I F z :=
    (eventuallyEq_of_mem (hOpen.mem_nhds hz) (fun y hy ↦ hRaw y (hOpenS hy))).mfderiv_eq
  have hVder (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      mfderiv IR I F z (0, 1) = D.complexStructure.tangentEndomorphism (z.2, F z)
        (mfderiv IR I F z (1, 0)) := by
    let w := Complex.equivRealProdCLM.symm z
    have hwU : w ∈ U := hz
    have h := hCR w (hUS hwU)
    rw [mfderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hwU) hUS)] at h
    change _ = (D.complexStructure.freezeSmooth w.im).toEndomorphism _ _ at h
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at h
    rw [complexToStrip_mfderiv hv hz, complexToStrip_mfderiv hv hz]
    exact h
  have hWCR (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      mfderiv IR I (stripMap W) z (1, 0) + P.complexStructure.tangentEndomorphism
        (z.2, stripMap W z) (stripTimeDerivative P W z) = 0 := by
    have hsm := hWsm.contMDiffAt (mem_of_superset (hOpen.mem_nhds hz) hOpenS)
    obtain ⟨h₁, h₂⟩ := chordFlowRawEnd_derivatives P hω.isNondegenerate hsm
    rw [hMf z hz, hRaw z (hOpenS hz)] at h₁ h₂
    let e := chordFlowTangentTransport P hω.isNondegenerate (F z) z.2
    change (e (mfderiv IR I F z (1, 0)) : E) = mfderiv IR I (stripMap W) z (1, 0) at h₁
    have h₂' : (e (mfderiv IR I F z (0, 1)) : E) = stripTimeDerivative P W z := h₂
    have hJ := hVder z hz
    change _ = (chordFlowPulledFamily P hω.isNondegenerate).tangentEndomorphism _ _ at hJ
    rw [chordFlowPulledFamily_apply] at hJ
    change mfderiv IR I F z (0, 1) = e.symm (P.complexStructure.tangentEndomorphism
      (z.2, chordFlow P 0 z.2 (F z)) (e (mfderiv IR I F z (1, 0)))) at hJ
    rw [← h₂', hJ, e.apply_symm_apply, ← hW z (hOpenS hz),
      P.complexStructure.tangentEndomorphism_apply_apply]
    let dOld : E := e (mfderiv IR I F z (1, 0))
    let dNew : E := mfderiv IR I (stripMap W) z (1, 0)
    have hread : dOld = dNew := h₁
    change dNew + -dOld = (0 : E)
    rw [hread, add_neg_cancel]
  let aV := boundaryAreaDensity form v complexStrip
  have hmass (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      stripDensity P W z = aV (Complex.equivRealProdCLM.symm z) := by
    have hsm := hWsm.contMDiffAt (mem_of_superset (hOpen.mem_nhds hz) hOpenS)
    have h := chordFlowRawEnd_area P hω hsm
    dsimp only at h
    rw [hMf z hz, hRaw z (hOpenS hz)] at h
    change stripDensity P W z = _
    rw [← show _ = stripDensity P W z from h]
    rw [complexToStrip_mfderiv hv hz, complexToStrip_mfderiv hv hz]
    have hq : Complex.equivRealProdCLM.symm z ∈ U := hz
    have hqs : complexStrip ∈ 𝓝 (Complex.equivRealProdCLM.symm z) :=
      mem_of_superset (hU.mem_nhds hq) hUS
    rw [show aV = boundaryAreaDensity form v complexStrip from rfl, boundaryAreaDensity,
      mfderivWithin_of_mem_nhds hqs]
    rfl
  let g := Complex.measurableEquivRealProd.symm
  have hμ : MeasurePreserving g := Complex.volume_preserving_equiv_real_prod.symm
  have hpre : g ⁻¹' U = openStrip := rfl
  have hmassInt : IntegrableOn (stripDensity P W) openStrip := by
    have h := (hμ.integrableOn_comp_preimage g.measurableEmbedding).2 (harea.mono_set hUS)
    rw [hpre] at h
    exact h.congr_fun (fun z hz ↦ (hmass z hz).symm) hOpen.measurableSet
  let u : Strip P inp out :=
    ⟨W, hW₀, hW₁, hL, hR, hWsm, hWCR, hmassInt⟩
  refine ⟨inp, out, u, ?_, ?_, ?_⟩
  · intro z hz
    change stripMap W (Complex.equivRealProdCLM z) = _
    rw [hW _ hz]
    change chordFlow P 0 z.im (v (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z))) = _
    rw [Complex.equivRealProdCLM.symm_apply_apply]
  · intro z hz
    rw [Strip.complexDensity, indicator_of_mem (show z ∈ Complex.equivRealProdCLM ⁻¹'
      openStrip from hz)]
    change stripDensity P W (Complex.equivRealProdCLM z) = aV z
    rw [hmass _ hz, Complex.equivRealProdCLM.symm_apply_apply]
  · change (∫ z in openStrip, stripDensity P W z) = _
    calc
      _ = ∫ z in openStrip, aV (g z) := setIntegral_congr_fun hOpen.measurableSet hmass
      _ = ∫ z in U, aV z := hpre ▸ hμ.setIntegral_preimage_emb g.measurableEmbedding aV U

end JainFirst.Floer.V4
