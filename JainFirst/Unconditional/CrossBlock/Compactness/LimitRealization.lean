module

public import JainFirst.NativeStripLimitChords
public import JainFirst.Native.GluingConstantStrip
public import JainFirst.StripBubbleAccounting
public import JainFirst.StripBubble2Native
public import JainFirst.LagrangianBoundaryEnergy
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The filled limit as an actual zero-Hamiltonian strip, values in a compact region

Package P6 of `research/agents/cross_block_bubbles/compactness/PLAN.md` (new zero-Hamiltonian realization lemma).

The compact-target realization `exists_hamiltonianStrip_of_straightened_limit` (NativeStripLimitRealization:62) is
stated through the chord flow and its straightened datum, which need `CompactSpace M` even to be stated. For zero
Hamiltonian no straightening is needed: the filled limit `v` itself is the strip. The two end points are produced by
the metric compactification `exists_nativeStrip_limit_compactification` (NativeStripLimitChords:33), applied to the
compact lower label `L₀ ∩ K` and the closed upper label `L₁`; they are intersection points of the labels in `K`,
hence constant zero-Hamiltonian chords (`Native.Gluing.constantChord`). The equation, the native density and the
exact area are read directly from the filled limit, as in the base proof with the identity in place of the flow.
The compactified map takes values in `K`.

No compactness of the target or of the label carriers is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.Floer JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)
local notation "U" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- Copy of the private `complexToStrip_mfderiv` of NativeStripLimitRealization: interior derivatives of a smooth
complex strip map, read in the real strip coordinates. -/
private theorem complexToStrip_mfderiv_confined {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v complexStrip)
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

/-- **Zero-Hamiltonian realization of a filled confined limit.** A smooth filled limit on the closed strip with the
frozen equation, both label traces, finite area and uniformly shrinking far slices, with values in a compact set
`K`, is the complex reading of an actual zero-Hamiltonian strip for the same pair. Its two end chords are the
constant chords at the two end points of the compactification (intersection points of the labels in `K`); its
native density and energy are the area density and area of the limit, and its compactified map takes values in
`K`. Replaces NativeStripLimitRealization:62 (whose statement needs `CompactSpace M`). -/
theorem exists_homogeneousStrip_of_filled_limit
    (P : StripData form) (_hω : form.IsSymplectic) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    {K : Set M} (hK : IsCompact K) {L₀ L₁ : Set M} (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hdisc : IsDiscrete (L₀ ∩ L₁)) {v : ℂ → M} (hv : ContMDiffOn Iℂ I ∞ v complexStrip)
    (hCR : ∀ z ∈ complexStrip,
      mfderivWithin Iℂ I v complexStrip z Complex.I =
        P.complexStructure.freezeSmooth z.im (v z) (mfderivWithin Iℂ I v complexStrip z (1 : ℂ)))
    (hv₀ : ∀ z : ℂ, z.im = 0 → v z ∈ L₀) (hv₁ : ∀ z : ℂ, z.im = 1 → v z ∈ L₁)
    (harea : IntegrableOn (boundaryAreaDensity form v complexStrip) complexStrip)
    (hw : ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (v ((s : ℂ) + t • Complex.I)) (v (s : ℂ)) < ε)
    (hvK : ∀ z ∈ complexStrip, v z ∈ K) :
    ∃ (input output : HamiltonianChord P L₀ L₁) (u : Strip P input output),
      (∀ z ∈ complexStrip, u.complexMap z = v z) ∧
      (∀ z ∈ U, u.complexDensity z = boundaryAreaDensity form v complexStrip z) ∧
      u.energy = ∫ z in U, boundaryAreaDensity form v complexStrip z ∧ range u.map ⊆ K := by
  -- the compact lower label `L₀ ∩ K` and the closed upper label `L₁`
  have hK₀ : IsCompact (L₀ ∩ K) := hK.inter_left hC₀
  have hdisc' : IsDiscrete ((L₀ ∩ K) ∩ L₁) := hdisc.mono (fun _ hx ↦ ⟨hx.1.1, hx.2⟩)
  have hv₀' (z : ℂ) (hz : z.im = 0) : v z ∈ L₀ ∩ K := by
    refine ⟨hv₀ z hz, hvK z ?_⟩
    change z.im ∈ Icc (0 : ℝ) 1
    rw [hz]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨a, b, V, ha, hb, hV, hV₀, hV₁⟩ := exists_nativeStrip_limit_compactification
    hK₀ hC₁ hdisc' hv.continuousOn hv₀' hv₁ hw
  -- the two constant chords at the end points
  let out : HamiltonianChord P L₀ L₁ := Native.Gluing.constantChord P hH ⟨a, ha.1.1, ha.2⟩
  let inp : HamiltonianChord P L₀ L₁ := Native.Gluing.constantChord P hH ⟨b, hb.1.1, hb.2⟩
  have hW₀ (t : ChordInterval) : V (chordStart, t) = out.val t := hV₀ t
  have hW₁ (t : ChordInterval) : V (chordFinish, t) = inp.val t := hV₁ t
  have hL (s : ChordInterval) : V (s, chordStart) ∈ L₀ := by
    obtain ⟨p, rfl⟩ := NativeInterface.V2.stripEndHomeomorph.surjective s
    induction p using EReal.rec with
    | bot => rw [NativeInterface.V2.stripEndHomeomorph_bot, hV₀]; exact ha.1.1
    | top => rw [NativeInterface.V2.stripEndHomeomorph_top, hV₁]; exact hb.1.1
    | coe r =>
      rw [NativeInterface.V2.stripEndHomeomorph_coe, hV]
      exact hv₀ _ rfl
  have hR (s : ChordInterval) : V (s, chordFinish) ∈ L₁ := by
    obtain ⟨p, rfl⟩ := NativeInterface.V2.stripEndHomeomorph.surjective s
    induction p using EReal.rec with
    | bot => rw [NativeInterface.V2.stripEndHomeomorph_bot, hV₀]; exact ha.2
    | top => rw [NativeInterface.V2.stripEndHomeomorph_top, hV₁]; exact hb.2
    | coe r =>
      rw [NativeInterface.V2.stripEndHomeomorph_coe, hV]
      exact hv₁ _ rfl
  have hVK (p : ChordInterval × ChordInterval) : V p ∈ K := by
    obtain ⟨s, t⟩ := p
    obtain ⟨q, rfl⟩ := NativeInterface.V2.stripEndHomeomorph.surjective s
    induction q using EReal.rec with
    | bot => rw [NativeInterface.V2.stripEndHomeomorph_bot, hV₀]; exact ha.1.2
    | top => rw [NativeInterface.V2.stripEndHomeomorph_top, hV₁]; exact hb.1.2
    | coe r =>
      rw [NativeInterface.V2.stripEndHomeomorph_coe, hV]
      apply hvK
      change (t : ℝ) ∈ Icc (0 : ℝ) 1
      exact t.property
  -- the strip map is the filled limit in real coordinates
  let F : ℝ × ℝ → M := v ∘ Complex.equivRealProdCLM.symm
  have hW (z : ℝ × ℝ) (hz : z ∈ closedStrip) : stripMap V z = F z := by
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    change V (stripParameter z.1, chordParameter z.2) = v (Complex.equivRealProdCLM.symm (z.1, z.2))
    rw [hV, ht]
  have hF : ContMDiffOn IR I ∞ F closedStrip := hv.comp
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have hWsm : ContMDiffOn IR I ∞ (stripMap V) closedStrip := hF.congr hW
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hOpenS : openStrip ⊆ closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hMf (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      mfderiv IR I (stripMap V) z = mfderiv IR I F z :=
    (eventuallyEq_of_mem (hOpen.mem_nhds hz) (fun y hy ↦ hW y (hOpenS hy))).mfderiv_eq
  -- zero Hamiltonian: the perturbed time derivative is the plain one
  have hTime (z : ℝ × ℝ) :
      stripTimeDerivative P V z = mfderiv IR I (stripMap V) z (0, 1) := by
    simp only [stripTimeDerivative]
    rw [show (fun x ↦ P.hamiltonian (z.2, x)) = fun _ ↦ 0 from funext (hH z.2),
      SmoothTwoForm.hamiltonianVectorField_const]
    simp only [Pi.zero_apply, sub_zero]
  -- the frozen equation in real strip coordinates
  have hVder (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      mfderiv IR I F z (0, 1) = P.complexStructure.tangentEndomorphism (z.2, F z)
        (mfderiv IR I F z (1, 0)) := by
    let w := Complex.equivRealProdCLM.symm z
    have hwU : w ∈ U := hz
    have h := hCR w (hUS hwU)
    rw [mfderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hwU) hUS)] at h
    change _ = (P.complexStructure.freezeSmooth w.im).toEndomorphism _ _ at h
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at h
    rw [complexToStrip_mfderiv_confined hv hz, complexToStrip_mfderiv_confined hv hz]
    exact h
  have hWCR (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      mfderiv IR I (stripMap V) z (1, 0) + P.complexStructure.tangentEndomorphism
        (z.2, stripMap V z) (stripTimeDerivative P V z) = 0 := by
    have hJ := hVder z hz
    rw [← hW z (hOpenS hz)] at hJ
    rw [hTime, hMf z hz, hJ, P.complexStructure.tangentEndomorphism_apply_apply]
    exact add_neg_cancel _
  -- the native density is the area density of the limit
  let aV := boundaryAreaDensity form v complexStrip
  have hmass (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      stripDensity P V z = aV (Complex.equivRealProdCLM.symm z) := by
    have hq : Complex.equivRealProdCLM.symm z ∈ U := hz
    have hqs : complexStrip ∈ 𝓝 (Complex.equivRealProdCLM.symm z) :=
      mem_of_superset (hU.mem_nhds hq) hUS
    rw [stripDensity, hTime, hMf z hz, hW z (hOpenS hz),
      complexToStrip_mfderiv_confined hv hz, complexToStrip_mfderiv_confined hv hz,
      show aV = boundaryAreaDensity form v complexStrip from rfl, boundaryAreaDensity,
      mfderivWithin_of_mem_nhds hqs]
    rfl
  let g := Complex.measurableEquivRealProd.symm
  have hμ : MeasurePreserving g := Complex.volume_preserving_equiv_real_prod.symm
  have hpre : g ⁻¹' U = openStrip := rfl
  have hmassInt : IntegrableOn (stripDensity P V) openStrip := by
    have h := (hμ.integrableOn_comp_preimage g.measurableEmbedding).2 (harea.mono_set hUS)
    rw [hpre] at h
    exact h.congr_fun (fun z hz ↦ (hmass z hz).symm) hOpen.measurableSet
  let u : Strip P inp out := ⟨V, hW₀, hW₁, hL, hR, hWsm, hWCR, hmassInt⟩
  refine ⟨inp, out, u, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change stripMap V (Complex.equivRealProdCLM z) = v z
    rw [hW _ hz]
    change v (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z)) = v z
    rw [Complex.equivRealProdCLM.symm_apply_apply]
  · intro z hz
    rw [Strip.complexDensity, indicator_of_mem (show z ∈ Complex.equivRealProdCLM ⁻¹'
      openStrip from hz)]
    change stripDensity P V (Complex.equivRealProdCLM z) = aV z
    rw [hmass _ hz, Complex.equivRealProdCLM.symm_apply_apply]
  · change (∫ z in openStrip, stripDensity P V z) = _
    calc
      _ = ∫ z in openStrip, aV (g z) := setIntegral_congr_fun hOpen.measurableSet hmass
      _ = ∫ z in U, aV z := hpre ▸ hμ.setIntegral_preimage_emb g.measurableEmbedding aV U
  · rintro _ ⟨p, rfl⟩
    exact hVK p

end JainFirst.Unconditional.CrossBlock.Confined
