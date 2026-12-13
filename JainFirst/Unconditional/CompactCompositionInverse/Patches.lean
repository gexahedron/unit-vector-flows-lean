module

public import JainFirst.Unconditional.CompactCompositionInverse.TwoSided
public import JainFirst.Native.StripAnalysis.StripThreePieceDefect
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseTargetCutoff

/-! Three open comparison patches with their actual trace maps. This generalizes the ordinary stage cutoff proof to arbitrary finite-dimensional state fibres and jet symbols. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)

open JainFirst.Floer.V4 JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.StripGluing

local instance splicePatchFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- On each patch the same pair of inverse fibre maps compares the actual trace
planes and the weighted first order symbols. -/
structure SplicePatch (δ : ℝ) (Q : ℝ → Planes) (S : ℝ → Symbol)
    (X : Planes) (A₀ : Symbol) (i : Fin 3) where
  /-- Comparison maps from the model fibre to the restored fibre. -/
  toWhole : ℝ → Point → Endo
  /-- Their pointwise inverses. -/
  fromWhole : ℝ → Point → Endo
  /-- Value bound of `toWhole`. -/
  bound₀ : ℝ
  /-- Derivative bound of `toWhole`. -/
  bound₁ : ℝ
  /-- Value bound of `fromWhole`. -/
  bound₂ : ℝ
  /-- Derivative bound of `fromWhole`. -/
  bound₃ : ℝ
  bound₀_nonneg : 0 ≤ bound₀
  bound₁_nonneg : 0 ≤ bound₁
  bound₂_nonneg : 0 ≤ bound₂
  bound₃_nonneg : 0 ≤ bound₃
  /-- The frame properties at every sufficiently long neck. -/
  eventually : ∀ᶠ R : ℝ in atTop,
    ContDiffOn ℝ ∞ (toWhole R) (spatialSpliceFramePatch R i ∩ Floer.closedStrip) ∧
    ContDiffOn ℝ ∞ (fromWhole R) (spatialSpliceFramePatch R i ∩ Floer.closedStrip) ∧
    (∀ s,
      ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo (toWhole R (s, 0))
        (shiftedStripPlanes X ((![R, 0, -R] : Fin 3 → ℝ) i) false s)
        (Q R false s)) ∧
      ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo (toWhole R (s, 1))
        (shiftedStripPlanes X ((![R, 0, -R] : Fin 3 → ℝ) i) true s)
        (Q R true s))) ∧
    (∀ s,
      ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo (fromWhole R (s, 0))
        (Q R false s)
        (shiftedStripPlanes X ((![R, 0, -R] : Fin 3 → ℝ) i) false s)) ∧
      ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo (fromWhole R (s, 1))
        (Q R true s)
        (shiftedStripPlanes X ((![R, 0, -R] : Fin 3 → ℝ) i) true s))) ∧
    (∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip, ∀ x,
      toWhole R z (fromWhole R z x) = x) ∧
    (∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
      ‖toWhole R z‖ ≤ bound₀ ∧ ‖fderiv ℝ (toWhole R) z‖ ≤ bound₁ ∧
        ‖fromWhole R z‖ ≤ bound₂ ∧ ‖fderiv ℝ (fromWhole R) z‖ ≤ bound₃)
  /-- The symbol defect of the uncut comparison map tends to zero on the patch. -/
  defect : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ spatialSpliceFramePatch R i →
      ‖(stripSmoothWeightSpliceSymbol (S R) δ z).comp
          (stripFibreJetField (toWhole R) z) -
        (toWhole R z).comp (A₀ (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)))‖ ≤ ε

theorem splice_cutoffs [FiniteDimensional ℝ V]
    (δ : ℝ) (Q : ℝ → Planes) (S : ℝ → Symbol)
    (hS : ∀ R, ∀ᵐ z ∂ν, ∀ w : V, S R z (0,w,0) = w)
    (X : Fin 3 → Planes) (A : Fin 3 → Symbol)
    (C : ∀ i, SplicePatch δ Q S (X i) (A i) i)
    (hLocalDs : ∀ i, ∀ᵐ z ∂ν, ∀ w : V, A i z (0,w,0) = w) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∃ (b : ∀ i : Fin 3, StripFibreMap
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i))
          (Q R))
        (c : ∀ i : Fin 3, StripFibreMap (Q R)
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i))),
        (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight R i z.1 • (C i).toWhole R z) ∧
        (∀ i, (c i).toFun = fun z ↦ threeStripTargetWeight R i z.1 • (C i).fromWhole R z) ∧
        (∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : V,
          ∑ i, (b i).toFun z ((c i).toFun z w) = w) ∧
        (∀ i, ‖(b i).sourceMap 0 4‖ ≤ B₀ ∧ ‖(c i).targetMap 4‖ ≤ B₁) ∧
        (∀ i, ∀ᵐ z ∂ν,
          ‖(stripSmoothWeightSpliceSymbol (S R) δ z).comp
              (stripFibreJetField (b i).toFun z) -
            ((b i).toFun z).comp (A i (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)))‖ ≤ ε) ∧
        (∀ i, ∀ᵐ z ∂ν,
          ‖(A i (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0))).comp
              (stripFibreJetField (c i).toFun z) -
            ((c i).toFun z).comp (stripSmoothWeightSpliceSymbol (S R) δ z)‖ ≤ ε) := by
  -- uniform bounds over the three patches
  let m₀ := ∑ j, (C j).bound₀
  let m₁ := ∑ j, (C j).bound₁
  let m₂ := ∑ j, (C j).bound₂
  let m₃ := ∑ j, (C j).bound₃
  have h₀ : ∀ i, (C i).bound₀ ≤ m₀ := fun i ↦
    Finset.single_le_sum (f := fun j ↦ (C j).bound₀) (fun j _ ↦ (C j).bound₀_nonneg)
      (Finset.mem_univ i)
  have h₁ : ∀ i, (C i).bound₁ ≤ m₁ := fun i ↦
    Finset.single_le_sum (f := fun j ↦ (C j).bound₁) (fun j _ ↦ (C j).bound₁_nonneg)
      (Finset.mem_univ i)
  have h₂ : ∀ i, (C i).bound₂ ≤ m₂ := fun i ↦
    Finset.single_le_sum (f := fun j ↦ (C j).bound₂) (fun j _ ↦ (C j).bound₂_nonneg)
      (Finset.mem_univ i)
  have h₃ : ∀ i, (C i).bound₃ ≤ m₃ := fun i ↦
    Finset.single_le_sum (f := fun j ↦ (C j).bound₃) (fun j _ ↦ (C j).bound₃_nonneg)
      (Finset.mem_univ i)
  have hm₀ : 0 ≤ m₀ := Finset.sum_nonneg (fun j _ ↦ (C j).bound₀_nonneg)
  have hm₁ : 0 ≤ m₁ := Finset.sum_nonneg (fun j _ ↦ (C j).bound₁_nonneg)
  have hm₂ : 0 ≤ m₂ := Finset.sum_nonneg (fun j _ ↦ (C j).bound₂_nonneg)
  have hm₃ : 0 ≤ m₃ := Finset.sum_nonneg (fun j _ ↦ (C j).bound₃_nonneg)
  -- the three eventual clauses at once
  have hEv : ∀ᶠ R : ℝ in atTop, ∀ i : Fin 3,
      ContDiffOn ℝ ∞ ((C i).toWhole R) (spatialSpliceFramePatch R i ∩ Floer.closedStrip) ∧
      ContDiffOn ℝ ∞ ((C i).fromWhole R) (spatialSpliceFramePatch R i ∩ Floer.closedStrip) ∧
      (∀ s,
        ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo ((C i).toWhole R (s, 0))
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i) false s)
          (Q R false s)) ∧
        ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo ((C i).toWhole R (s, 1))
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i) true s)
          (Q R true s))) ∧
      (∀ s,
        ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo ((C i).fromWhole R (s, 0))
          (Q R false s)
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i) false s)) ∧
        ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo ((C i).fromWhole R (s, 1))
          (Q R true s)
          (shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i) true s))) ∧
      (∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip, ∀ x,
        (C i).toWhole R z ((C i).fromWhole R z x) = x) ∧
      (∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
        ‖(C i).toWhole R z‖ ≤ (C i).bound₀ ∧ ‖fderiv ℝ ((C i).toWhole R) z‖ ≤ (C i).bound₁ ∧
          ‖(C i).fromWhole R z‖ ≤ (C i).bound₂ ∧
          ‖fderiv ℝ ((C i).fromWhole R) z‖ ≤ (C i).bound₃) := by
    filter_upwards [(C 0).eventually, (C 1).eventually, (C 2).eventually] with R e₀ e₁ e₂ i
    fin_cases i
    · exact e₀
    · exact e₁
    · exact e₂
  have hDef : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ i : Fin 3,
      ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ spatialSpliceFramePatch R i →
        ‖(stripSmoothWeightSpliceSymbol (S R) δ z).comp
            (stripFibreJetField ((C i).toWhole R) z) -
          ((C i).toWhole R z).comp (A i (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)))‖ ≤ ε := by
    intro ε hε
    filter_upwards [(C 0).defect ε hε, (C 1).defect ε hε, (C 2).defect ε hε] with R e₀ e₁ e₂ i
    fin_cases i
    · exact e₀
    · exact e₁
    · exact e₂
  let K := 64 * JainFirst.StripGluing.cutoffDerivativeBound
  have hK : 0 ≤ K := mul_nonneg (by norm_num) JainFirst.StripGluing.cutoffDerivativeBound_nonneg
  refine ⟨m₀ + m₁ + K * m₀, m₂, add_nonneg (add_nonneg hm₀ hm₁) (mul_nonneg hK hm₀), hm₂, ?_⟩
  intro ε hε
  let M := 1 + m₂ * (m₂+m₃)
  have hM : 0 < M := by dsimp [M]; positivity
  let γ := min (ε / 2) (ε / (2 * M))
  have hγ : 0 < γ := lt_min (half_pos hε) (div_pos hε (by positivity))
  have hγL : γ ≤ ε / 2 := min_le_left _ _
  have hγR : m₂ * (γ * (m₂+m₃)) ≤ ε / 2 := by
    calc
      _ = γ * (m₂ * (m₂+m₃)) := by ring
      _ ≤ γ * M := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hγ.le
      _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = _ := by field_simp [hM.ne']
  let T₀ := max (16 : ℝ) (max (2 * K * m₀ / ε) (2 * K * m₂ / ε))
  filter_upwards [eventually_ge_atTop T₀, hEv, hDef γ hγ] with R hR hData hComp
  have hD := hData
  have h16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := by linarith
  have hSmall : (K / R) * m₀ ≤ ε / 2 := by
    have h := ((le_max_left (2 * K * m₀ / ε) (2 * K * m₂ / ε)).trans
      (le_max_right (16 : ℝ) _)).trans hR
    have h' := (div_le_iff₀ hε).1 h
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hR₀).2 (by nlinarith only [h'])
  have hSmallR : (32 * JainFirst.StripGluing.cutoffDerivativeBound / R) * m₂ ≤ ε / 2 := by
    have h := ((le_max_right (2 * K * m₀ / ε) (2 * K * m₂ / ε)).trans
      (le_max_right (16 : ℝ) _)).trans hR
    have h' := (div_le_iff₀ hε).1 h
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hR₀).2
    have hBase := mul_le_mul_of_nonneg_right (show 32 * JainFirst.StripGluing.cutoffDerivativeBound
        ≤ K by dsimp [K]; nlinarith [JainFirst.StripGluing.cutoffDerivativeBound_nonneg]) hm₂
    nlinarith only [h',hBase]
  obtain ⟨b, c, hb, hc, hPart, hB⟩ := exists_threeStripFibreMaps (by linarith : 1 ≤ R)
    (fun i ↦ shiftedStripPlanes (X i) ((![R, 0, -R] : Fin 3 → ℝ) i))
    (Q R) (spatialSpliceFramePatch R)
    (isOpen_spatialSpliceFramePatch R)
    (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hR₀)
    (fun i ↦ (C i).toWhole R) (fun i ↦ (C i).fromWhole R)
    (fun i ↦ (hD i).1) (fun i ↦ (hD i).2.1) (fun i ↦ (hD i).2.2.1) (fun i ↦ (hD i).2.2.2.1)
    (fun i ↦ (hD i).2.2.2.2.1) hm₀ hm₁ hm₂ hm₃
    (fun i z hz ↦ ((hD i).2.2.2.2.2 z hz).1.trans (h₀ i))
    (fun i z hz ↦ ((hD i).2.2.2.2.2 z hz).2.1.trans (h₁ i))
    (fun i z hz ↦ ((hD i).2.2.2.2.2 z hz).2.2.1.trans (h₂ i))
    (fun i z hz ↦ ((hD i).2.2.2.2.2 z hz).2.2.2.trans (h₃ i)) 4
  have hA' : ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : V,
      stripSmoothWeightSpliceSymbol (S R) δ z (0, w, 0) = w := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae (S R) δ,
      hS R] with z hz ha w
    rw [hz, ha, smul_zero, sub_zero]
  refine ⟨b,c,hb,hc,hPart,hB,?_,?_⟩
  · intro i
    apply (norm_threeStripSource_cutoff_symbol_defect hR₀ i (b i) (spatialSpliceFramePatch R i)
      (isOpen_spatialSpliceFramePatch R i) ((C i).toWhole R) (hb i)
      (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hR₀ i) (hD i).1
      (stripSmoothWeightSpliceSymbol (S R) δ) (A i)
      ((![R,0,-R] : Fin 3 → ℝ) i) hγ.le hm₀
      (fun z hz ↦ ((hD i).2.2.2.2.2 z hz).1.trans (h₀ i)) hA' (hComp i)).mono
    intro z hz
    dsimp only [K] at hSmall
    exact hz.trans (by linarith only [hSmall,hγL])
  · intro i
    let shift : ℝ := ((![R,0,-R] : Fin 3 → ℝ) i)
    let N := stripSmoothWeightSpliceSymbol (S R) δ
    have hReverse : ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i →
        ‖(A i (z + (shift,0))).comp (stripFibreJetField ((C i).fromWhole R) z) -
          ((C i).fromWhole R z).comp (N z)‖ ≤ m₂ * (γ * (m₂+m₃)) := by
      filter_upwards [hComp i,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
        with z hf hz hp
      have hh : ∀ᶠ w in 𝓝 z, w ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip :=
        inter_mem ((isOpen_spatialSpliceFramePatch R i).mem_nhds hp)
          ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      have hd : spatialSpliceFramePatch R i ∩ Floer.closedStrip ∈ 𝓝 z :=
        mem_of_superset hh (inter_subset_inter_right _ (fun _ hw ↦ Ioo_subset_Icc_self hw))
      have hInv : ∀ᶠ w in 𝓝 z,
          LeftInverse ((C i).toWhole R w) ((C i).fromWhole R w) ∧
            LeftInverse ((C i).fromWhole R w) ((C i).toWhole R w) := by
        filter_upwards [hh] with w hw
        have htf : LeftInverse ((C i).toWhole R w) ((C i).fromWhole R w) :=
          (hD i).2.2.2.2.1 w ⟨hw.1,Ioo_subset_Icc_self hw.2⟩
        have hsurj := htf.surjective
        have hinj : Injective ((C i).toWhole R w) :=
          (LinearMap.injective_iff_surjective (f := ((C i).toWhole R w).toLinearMap)).2 hsurj
        exact ⟨htf,fun x ↦ hinj (htf ((C i).toWhole R w x))⟩
      have hOut : DifferentiableAt ℝ ((C i).toWhole R) z :=
        (((hD i).1 z ⟨hp,Ioo_subset_Icc_self hz⟩).contDiffAt hd).differentiableAt (by simp)
      have hIn : DifferentiableAt ℝ ((C i).fromWhole R) z :=
        (((hD i).2.1 z ⟨hp,Ioo_subset_Icc_self hz⟩).contDiffAt hd).differentiableAt (by simp)
      exact norm_reverse_frameSymbol_defect_le hOut hIn
        (hInv.mono (fun _ h ↦ h.1)) (hInv.mono (fun _ h ↦ h.2)) (N z) (A i (z+(shift,0)))
        hγ.le (((hD i).2.2.2.2.2 z ⟨hp,hz⟩).2.2.1.trans (h₂ i))
        (((hD i).2.2.2.2.2 z ⟨hp,hz⟩).2.2.2.trans (h₃ i)) (hf hp)
    have hDs := (measurePreserving_nativeStripShift shift).quasiMeasurePreserving.tendsto_ae.eventually
      (hLocalDs i)
    apply (norm_canonical_target_cutoff_symbol_defect hR₀ i (c i) ((C i).fromWhole R) (hc i)
      (hD i).2.1 N (A i) shift (by positivity) hm₂
      (fun z hz ↦ ((hD i).2.2.2.2.2 z hz).2.2.1.trans (h₂ i)) hDs hReverse).mono
    intro z hz
    exact hz.trans (by linarith only [hγR,hSmallR])

end JainFirst.Native.StripAnalysis
