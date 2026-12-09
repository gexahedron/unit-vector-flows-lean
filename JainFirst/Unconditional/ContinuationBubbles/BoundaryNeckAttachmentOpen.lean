module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentCompact
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentNativeChart
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingOpenGraph
import all JainFirst.StripCompactnessRescaling

/-! Exact boundary no-neck matching in a tame open neighborhood of the
actual compact graph carrier. This works for the product graph and the
original inverse-gauge graph, including noncompact physical targets. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open ContinuationCentralEquationPassage ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

/-- The genuine confined graph needs only local taming. Its equation
is required on the open half-plane and extends to the actual boundary
trace by continuity of the within derivative. -/
theorem exists_open_graph_boundary_neck_attachment
    (hω : form.IsSymplectic) (U : Opens M)
    (hT : ∀ x ∈ U, ∀ a ≠ 0, 0 < form.eval₂ x a (J x a))
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    {p : M} (hp : p ∈ K) (hpL : p ∈ range j) :
    ∃ η > 0, ∃ θ > 0, ∀ {u : ℕ → ℂ → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      (∀ i, 0 < ε i) → (∀ i, 0 < ρ i) → Tendsto (fun i ↦ ε i / ρ i) atTop (𝓝 0) →
      (∀ i, (c i).im = 0) → ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ i in atTop, ∃ O : Set ℂ, IsOpen O ∧ O ⊆ {z | z.im < 1} ∧
        ContMDiffOn IC I ∞ (u i) (HP ∩ O) ∧
        boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)) ⊆ O ∧ MapsTo (u i) (HP ∩ O) K ∧
        (∀ z ∈ O, z.im = 0 → u i z ∈ range j) ∧
        (∀ z ∈ O, 0 < z.im → mfderiv IC I (u i) z Complex.I =
          J (u i z) (mfderiv IC I (u i) z (1 : ℂ))) ∧
        (∫ z in boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)),
          boundaryAreaDensity form (u i) HP z) < θ) →
      (∀ᶠ i in atTop, dist (e (u i (c i + ((ρ i*b : ℝ) : ℂ)))) (e p) < η) →
      ∀ {parent child : ℝ → M} {q : M}, MapsTo parent univ K → MapsTo child univ K → q ∈ K →
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p) → Tendsto child atTop (𝓝 q) →
      (∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun i ↦ u i (c i + ((ρ i*t : ℝ) : ℂ))) atTop (𝓝 (parent t))) →
      (∀ R ≥ 2*a, Tendsto (fun i ↦ u i (c i + ((ε i*R : ℝ) : ℂ))) atTop (𝓝 (child R))) →
      p = q := by
  classical
  let base : U := ⟨p,hKU hp⟩
  let ΩU : SmoothTwoForm I U := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form
  let JU := restrictGraphStructure J U
  let eU : U → W := e ∘ Subtype.val
  let KU : Set U := Subtype.val ⁻¹' K
  let jU := openGraphLabel U hL.isImmersion.contMDiff.continuous
  have hjuR : range jU = (Subtype.val : U → M) ⁻¹' range j := openGraphLabel_range ..
  have hpU : base ∈ range jU := hjuR.symm ▸ hpL
  obtain ⟨pU,hpU⟩ := hpU
  have heU : IsEmbedding eU := he.comp IsEmbedding.subtypeVal
  have hKUc : IsCompact KU := by
    apply IsEmbedding.subtypeVal.isCompact_iff.2
    have heq : (Subtype.val : U → M) '' KU = K := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact hq
      · intro hx
        exact ⟨⟨x,hKU hx⟩,hx,rfl⟩
    exact heq ▸ hK
  obtain ⟨η,hη,θ,hθ,hMatch⟩ := exists_boundary_neck_attachment_of_compact_padded_area
    (hω.mpullback_subtype_val U) (restrictGraphStructure_tame U hT)
    (openGraphLabel_isLagrangian U hω.isNondegenerate hL)
    (openGraphLabel_closed U hL.isImmersion.contMDiff.continuous hLC)
    heU (heS.comp contMDiff_subtype_val) hKUc pU
  refine ⟨η,hη,θ,hθ,?_⟩
  intro u c ε ρ hε hρ hRatio hc a b ha hb hPadded hAnchor parent child q hPK hCK hq
    hParent hChild hOut hIn
  let w (i : ℕ) (z : ℂ) : U := if hz : u i z ∈ U then ⟨u i z,hz⟩ else base
  have hRead (i : ℕ) (z : ℂ) (hk : u i z ∈ K) : (w i z : M) = u i z := by
    have hm : u i z ∈ U := hKU hk
    change ↑(if h : u i z ∈ U then (⟨u i z,h⟩ : U) else base) = u i z
    rw [dite_eq_left hm]
  let parentU (t : ℝ) : U := ⟨parent t,hKU (hPK (mem_univ _))⟩
  let childU (R : ℝ) : U := ⟨child R,hKU (hCK (mem_univ _))⟩
  let qU : U := ⟨q,hKU hq⟩
  have hBracket : ∀ᶠ i in atTop, ∃ O : Set ℂ,
      IsOpen O ∧ ContMDiffOn IC I 3 (w i) (HP ∩ O) ∧
      boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)) ⊆ O ∧ MapsTo (w i) (HP ∩ O) KU ∧
      (∀ z ∈ O, z.im = 0 → w i z ∈ range jU) ∧
      (∀ z ∈ HP ∩ O, mfderivWithin IC I (w i) HP z Complex.I =
        JU (w i z) (mfderivWithin IC I (w i) HP z (1 : ℂ))) ∧
      (∫ z in boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)),
        boundaryAreaDensity ΩU (w i) HP z) < θ := by
    filter_upwards [hPadded] with i hi
    obtain ⟨O,hO,hO1,hu,hWide,huK,hTrace,hEq,hMass⟩ := hi
    let T := boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b))
    have hW : ContMDiffOn IC I ∞ (w i) (HP ∩ O) :=
      (ContMDiffOn.subtypeVal_comp_iff U _ _).mp (hu.congr fun z hz ↦ hRead i z (huK hz))
    have hCRint (z : ℂ) (hz : z ∈ O) (him : 0 < z.im) :
        mfderiv IC I (w i) z Complex.I = JU (w i z) (mfderiv IC I (w i) z (1 : ℂ)) := by
      have hN := (hO.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hz,him⟩
      have heq : (Subtype.val : U → M) ∘ w i =ᶠ[𝓝 z] u i :=
        Filter.mem_of_superset hN (fun t (ht : t ∈ O ∩ {q : ℂ | 0 < q.im}) ↦
          hRead i t (huK ⟨(show 0 < t.im from ht.2).le,ht.1⟩))
      let L := Manifold.tangentSpaceOpenEquiv (I := I) (w i z)
      have hD (a : ℂ) : L (mfderiv IC I (w i) z a) = mfderiv IC I (u i) z a := by
        have hh := DFunLike.congr_fun (heq.mfderiv_eq (I := IC) (I' := I)) a
        erw [Manifold.mfderiv_subtype_val_comp_apply] at hh
        erw [Manifold.tangentSpaceOpenEquiv_apply]
        exact hh
      have hJ :
          JU (w i z) (mfderiv IC I (w i) z (1 : ℂ)) =
            L.symm (J (w i z : M) (L (mfderiv IC I (w i) z (1 : ℂ)))) := by
        rw [show JU = restrictGraphStructure J U from rfl,restrictGraphStructure,
          ContMDiffAlmostComplexStructure.toSmooth_apply,
          ContMDiffAlmostComplexStructure.restrictOpen_apply,
          SmoothAlmostComplexStructure.toContMDiff_apply]
      have hbase := hRead i z (huK ⟨him.le,hz⟩)
      apply L.injective
      erw [hJ,ContinuousLinearEquiv.apply_symm_apply,hD,hD,hbase]
      exact hEq z hz him
    have hS : HP ∩ O = complexStrip ∩ O := by
      ext z
      change (0 ≤ z.im ∧ z ∈ O) ↔ (z.im ∈ Icc (0 : ℝ) 1 ∧ z ∈ O)
      exact ⟨fun h ↦ ⟨⟨h.1,(show z.im < 1 from hO1 h.2).le⟩,h.2⟩,
        fun h ↦ ⟨h.1.1,h.2⟩⟩
    have hEq' (z : ℂ) (hz : z ∈ HP ∩ O) :
        mfderivWithin IC I (w i) HP z Complex.I = JU (w i z) (mfderivWithin IC I (w i) HP z (1 : ℂ)) := by
      have hh := closed_graph_equation_of_interior (J := JU) hO (hS ▸ hW)
        (fun z hz ↦ hCRint z hz.2 hz.1.1) z (hS ▸ hz)
      rw [← hS,mfderivWithin_inter (hO.mem_nhds hz.2)] at hh
      exact hh
    have hE : ∫ z in T,boundaryAreaDensity ΩU (w i) HP z =
        ∫ z in T,boundaryAreaDensity form (u i) HP z := by
      apply integral_congr_ae
      have hTc := (boundaryNeckHalfAnnulus_isCompact (c i) (ε i*a/2) (2*(ρ i*b))).measurableSet
      have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
        rw [ae_iff]
        simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
      filter_upwards [ae_restrict_mem hTc,ae_restrict_of_ae hAe] with z hz him
      have hzO := hWide hz
      have hiPos : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm him)
      have hNh : HP ∈ 𝓝 z := mem_of_superset
        ((isOpen_lt continuous_const continuous_im).mem_nhds hiPos) (fun t hh ↦ (show 0 < t.im from hh).le)
      have hN := (hO.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hzO,hiPos⟩
      have heq : (Subtype.val : U → M) ∘ w i =ᶠ[𝓝 z] u i :=
        Filter.mem_of_superset hN (fun t (ht : t ∈ O ∩ {q : ℂ | 0 < q.im}) ↦
          hRead i t (huK ⟨(show 0 < t.im from ht.2).le,ht.1⟩))
      have hD (a : ℂ) : (mfderiv IC I (w i) z a : E) = mfderiv IC I (u i) z a := by
        have hh := DFunLike.congr_fun (heq.mfderiv_eq (I := IC) (I' := I)) a
        erw [Manifold.mfderiv_subtype_val_comp_apply] at hh
        exact hh
      have hbase := hRead i z (huK ⟨hz.1,hzO⟩)
      simp only [boundaryAreaDensity,mfderivWithin_of_mem_nhds hNh]
      change (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form
        : SmoothTwoForm I U).eval₂ _ _ _ = _
      rw [SmoothForm.eval₂_mpullback,Manifold.mfderiv_subtype_val]
      erw [Manifold.tangentSpaceOpenEquiv_apply,Manifold.tangentSpaceOpenEquiv_apply,hD,hD,hbase]
    refine ⟨O,hO,hW.of_le (by simp),hWide,?_,?_,hEq',?_⟩
    · intro z hz
      change (w i z : M) ∈ K
      rw [hRead i z (huK hz)]
      exact huK hz
    · intro z hz him
      rw [hjuR]
      change (w i z : M) ∈ range j
      rw [hRead i z (huK ⟨him.ge,hz⟩)]
      exact hTrace z hz him
    · exact hE ▸ hMass
  have hOuterGeom (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) : ∀ᶠ i in atTop,
      c i + ((ρ i*t : ℝ) : ℂ) ∈ boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)) := by
    have hh : Tendsto (fun i ↦ (ε i/ρ i)*(a/2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRatio.mul_const (a/2)
    filter_upwards [hh.eventually (Iio_mem_nhds ht.1)] with i hi
    rw [show (ε i/ρ i)*(a/2) = (ε i*a/2)/ρ i by ring] at hi
    have h₂ : ρ i*t ≤ 2*(ρ i*b) := by
      nlinarith [mul_le_mul_of_nonneg_left (show t ≤ 2*b by linarith [ht.2]) (hρ i).le]
    refine ⟨by simp [hc i],?_⟩
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (hρ i) ht.1)]
    exact ⟨by nlinarith [((div_lt_iff₀ (hρ i)).1 hi)],h₂⟩
  have hInnerGeom (R : ℝ) (hR : 2*a ≤ R) : ∀ᶠ i in atTop,
      c i + ((ε i*R : ℝ) : ℂ) ∈ boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)) := by
    have hh : Tendsto (fun i ↦ (ε i/ρ i)*R) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRatio.mul_const R
    filter_upwards [hh.eventually (Iio_mem_nhds hb)] with i hi
    rw [show (ε i/ρ i)*R = (ε i*R)/ρ i by ring] at hi
    have hR₀ : 0 < R := by linarith
    refine ⟨by simp [hc i],?_⟩
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (hε i) hR₀)]
    exact ⟨by
      have h := mul_le_mul_of_nonneg_left (show a/2 ≤ R by linarith) (hε i).le
      linarith only [h],
      by nlinarith [((div_lt_iff₀ (hρ i)).1 hi),mul_pos (hρ i) hb]⟩
  have hSamples (x : ℕ → ℂ)
      (hx : ∀ᶠ i in atTop,x i ∈ boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b))) :
      (fun i ↦ (w i (x i) : M)) =ᶠ[atTop] (fun i ↦ u i (x i)) := by
    filter_upwards [hx,hPadded] with i hi hi'
    obtain ⟨O,_,_,_,hO,hK,_,_,_⟩ := hi'
    exact hRead i (x i) (hK ⟨hi.1,hO hi⟩)
  have hAnchor' : ∀ᶠ i in atTop, dist (eU (w i (c i + ((ρ i*b : ℝ) : ℂ)))) (eU (jU pU)) < η := by
    have hh : ∀ᶠ i in atTop,
        c i + ((ρ i*b : ℝ) : ℂ) ∈ boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)) := by
      have h := hRatio.mul_const (a/2)
      have hh' : Tendsto (fun i ↦ (ε i/ρ i)*(a/2)) atTop (𝓝 0) := by simpa only [zero_mul] using h
      filter_upwards [hh'.eventually (Iio_mem_nhds hb)] with i hi
      rw [show (ε i/ρ i)*(a/2) = (ε i*a/2)/ρ i by ring] at hi
      refine ⟨by simp [hc i],?_⟩
      rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (hρ i) hb)]
      exact ⟨by nlinarith [((div_lt_iff₀ (hρ i)).1 hi)],by linarith [mul_pos (hρ i) hb]⟩
    filter_upwards [hAnchor,hSamples _ hh] with i hi heq
    change dist (e (w i (c i + ((ρ i*b : ℝ) : ℂ)) : M)) (e (jU pU : M)) < η
    rwa [heq,hpU]
  have hResult := hMatch hε hρ hRatio hc ha hb hBracket hAnchor' (parent := parentU) (child := childU)
    (q := qU)
    (by change Tendsto parentU (𝓝[>] 0) (𝓝 (jU pU)); rw [hpU]; exact tendsto_subtype_rng.mpr hParent)
    (tendsto_subtype_rng.mpr hChild)
    (fun t ht ↦ tendsto_subtype_rng.mpr ((hOut t ht).congr' ((hSamples _ (hOuterGeom t ht)).symm)))
    (fun R hR ↦ tendsto_subtype_rng.mpr ((hIn R hR).congr' ((hSamples _ (hInnerGeom R hR)).symm)))
  exact congrArg (Subtype.val : U → M) (hpU.symm.trans hResult)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_open_graph_boundary_neck_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_open_graph_boundary_neck_attachment
