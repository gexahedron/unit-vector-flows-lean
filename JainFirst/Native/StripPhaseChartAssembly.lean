module

public import JainFirst.Native.StripLocalPhaseQuotient
public import JainFirst.NativeInterface.V2.StripSectionChartRestriction
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.Data

/-! Pull the actual phase slice back to the realized full-state chart. -/

public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.StripSectionChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 125000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : PairData (form := form)) {L₀ L₁ : Set M}
  (input output : Chord A L₀ L₁) {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
  (c : StripSectionChart A input output p δ)

local notation "State" => StripW1p δ c.planes p
local notation "Native" => Subtype (fun u : NativeInterface.Strip input output ↦ Floer.Strip.Nonstationary u)
local notation "Square" => (Floer.ChordInterval × Floer.ChordInterval)
local notation "Maps" => C(Square, M)

/-- Restrict the completed chart to the native open phase neighbourhood.
The full zeros still have an open native image. The actual sliced zeros
embed openly in the translation quotient with the same represented maps. -/
theorem exists_restrict_openPhaseSlice
    {lower upper : BraneData I M} (hc : c.SectionRealized A input output lower upper)
    (u : Native) (N : Set State) (hN : IsOpen N) (hN₀ : 0 ∈ N) (hSub : N ⊆ c.region)
    (hMapCont : ContinuousOn c.map N)
    (r : {b : State // b ∈ N ∧ c.sectionMap b = 0} → Native)
    (hr : IsOpenEmbedding r) (hrMap : ∀ b, (r b).val.map = c.map b.val)
    (hr₀ : ∃ b, b.val = 0 ∧ r b = u)
    (slice : State →L[ℝ] ℝ) (F : ℝ → Maps → ℝ)
    (hF : Continuous (uncurry F))
    (hD : Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ F a p.2) p.1))
    (hF₀ : F 0 u.val.map = 0) (hD₀ : 0 < deriv (fun a ↦ F a u.val.map) 0)
    (hShift : ∀ a m, F a m = F 0 (Floer.compactStripShift a m))
    (O : Set Maps) (hO : IsOpen O) (hO₀ : u.val.map ∈ O)
    (hRead : ∀ b ∈ N, c.map b ∈ O → F 0 (c.map b) = slice b) :
    ∃ N' : Set State, IsOpen N' ∧ 0 ∈ N' ∧ N' ⊆ N ∧
      (c.restrict N').SectionRealized A input output lower upper ∧
      ∃ r' : {b : State // b ∈ N' ∧ c.sectionMap b = 0} → Native,
        IsOpenEmbedding r' ∧ (∀ b, (r' b).val.map = c.map b.val) ∧
        (∃ b, b.val = 0 ∧ r' b = u) ∧
        (∀ b : {b : State // b ∈ N' ∧ c.sectionMap b = 0},
          c.map b.val ∈ O ∧ 0 < deriv (fun a ↦ F a (c.map b.val)) 0) ∧
        IsOpenEmbedding
          (fun b : {b : slice.ker // b.val ∈ N' ∧ c.sectionMap b.val = 0} ↦
            stripPoint A input output (r' ⟨b.val.val, b.property⟩)) := by
  let m (v : Native) : Maps := v.val.map
  have hReadMap : IsInducing (fun v : NativeInterface.Strip input output ↦ v.map) :=
    IsInducing.induced _
  have hNative : IsInducing (Subtype.val : Native → NativeInterface.Strip input output) :=
    IsInducing.induced _
  have hmInd : IsInducing m := hReadMap.comp hNative
  let positive : Set Maps := {v | 0 < deriv (fun a ↦ F a v) 0}
  have hPositive : IsOpen positive := isOpen_Ioi.preimage
    (hD.comp (continuous_const.prodMk continuous_id))
  let W₀ := (range r ∩ m ⁻¹' O) ∩ m ⁻¹' positive
  have hW₀ : IsOpen W₀ := (hr.isOpen_range.inter (hO.preimage hmInd.continuous)).inter
    (hPositive.preimage hmInd.continuous)
  obtain ⟨b₀, hb₀, hru⟩ := hr₀
  have huW₀ : u ∈ W₀ := ⟨⟨⟨b₀, hru⟩, hO₀⟩, hD₀⟩
  obtain ⟨W, hW, huW, hWW₀, hQuotient⟩ :=
    exists_stripPhase_openSlice A input output u F hF hD hF₀ hD₀ hShift W₀ hW₀ huW₀
  obtain ⟨Ω, hΩ, hΩW⟩ := hmInd.isOpen_iff.mp hW
  let N' := N ∩ c.map ⁻¹' Ω
  have hN' : IsOpen N' := hMapCont.isOpen_inter_preimage hN hΩ
  have hMap0 : c.map 0 = u.val.map := by simpa only [hb₀, hru] using (hrMap b₀).symm
  have huΩ : m u ∈ Ω := show u ∈ m ⁻¹' Ω from hΩW.symm ▸ huW
  have hN'₀ : 0 ∈ N' := by
    refine ⟨hN₀, ?_⟩
    change c.map 0 ∈ Ω
    rw [hMap0]
    exact huΩ
  let Z : Set State := {b | b ∈ N' ∧ c.sectionMap b = 0}
  let Z₀ : Set State := {b | b ∈ N ∧ c.sectionMap b = 0}
  have hZSub : Z ⊆ Z₀ := fun _ hb ↦ ⟨hb.1.1, hb.2⟩
  let r' := r ∘ Set.inclusion hZSub
  have hMap (b : Z) : m (r' b) = c.map b.val := hrMap (Set.inclusion hZSub b)
  have hInW (b : Z) : r' b ∈ W := by
    rw [← hΩW]
    change m (r' b) ∈ Ω
    rw [hMap b]
    exact b.property.1.2
  have hRange : range r' = W := by
    ext v
    constructor
    · rintro ⟨b, rfl⟩
      exact hInW b
    · intro hv
      obtain ⟨b, hb⟩ := (hWW₀ hv).1.1
      have hbΩ : r b ∈ m ⁻¹' Ω := by rw [hΩW, hb]; exact hv
      have hmapΩ : c.map b.val ∈ Ω := by
        change m (r b) ∈ Ω at hbΩ
        rwa [show m (r b) = c.map b.val from hrMap b] at hbΩ
      let z : Z := ⟨b.val, ⟨b.property.1, hmapΩ⟩, b.property.2⟩
      exact ⟨z, hb⟩
  have hEmb : IsEmbedding r' := hr.isEmbedding.comp (IsEmbedding.inclusion hZSub)
  have hr' : IsOpenEmbedding r' := ⟨hEmb, hRange.symm ▸ hW⟩
  have hLocal (b : Z) : c.map b.val ∈ O ∧ 0 < deriv (fun a ↦ F a (c.map b.val)) 0 := by
    have hmem := hWW₀ (hInW b)
    have hmemO : m (r' b) ∈ O := hmem.1.2
    have hmemD : m (r' b) ∈ positive := hmem.2
    rw [hMap b] at hmemO hmemD
    exact ⟨hmemO, hmemD⟩
  have hRead' (b : Z) : F 0 (c.map b.val) = slice b.val :=
    hRead b.val b.property.1.1 (hLocal b).1
  let Zs := {b : slice.ker // b.val ∈ N' ∧ c.sectionMap b.val = 0}
  let into (b : Zs) : Z := ⟨b.val.val, b.property⟩
  have hInto : IsEmbedding into := by
    apply (IsEmbedding.of_comp_iff (f := into) (IsEmbedding.subtypeVal :
      IsEmbedding (Subtype.val : Z → State))).mp
    exact (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : slice.ker → State)).comp
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : Zs → slice.ker))
  let Wphase := W ∩ {v : Native | F 0 v.val.map = 0}
  have hPhase (b : Zs) : F 0 (r' (into b)).val.map = 0 := by
    change F 0 (m (r' (into b))) = 0
    rw [hMap, hRead']
    exact b.val.property
  let rphase (b : Zs) : Wphase := ⟨r' (into b), hInW (into b), hPhase b⟩
  have hRphase : IsEmbedding rphase := (IsEmbedding.of_comp_iff (f := rphase)
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : Wphase → Native))).mp (hEmb.comp hInto)
  have hSurj : Surjective rphase := by
    intro v
    obtain ⟨b, hb⟩ : v.val ∈ range r' := hRange.symm ▸ v.property.1
    have hbphase : F 0 (c.map b.val) = 0 := by
      rw [← hMap b, hb]
      exact v.property.2
    have hs : slice b.val = 0 := (hRead' b).symm.trans hbphase
    let z : Zs := ⟨⟨b.val, hs⟩, b.property⟩
    have he : into z = b := Subtype.ext rfl
    exact ⟨z, Subtype.ext (show r' (into z) = v.val by rw [he, hb])⟩
  have hQ := hQuotient.comp (hRphase.isOpenEmbedding_of_surjective hSurj)
  let z₀ : Z := ⟨0, hN'₀, hb₀ ▸ b₀.property.2⟩
  have hz₀ : Set.inclusion hZSub z₀ = b₀ := Subtype.ext hb₀.symm
  have hr'u : r' z₀ = u := by simpa only [r', comp_apply, hz₀] using hru
  exact ⟨N', hN', hN'₀, inter_subset_left, hc.restrict hN' (inter_subset_left.trans hSub),
    r', hr', hMap, ⟨z₀, rfl, hr'u⟩, hLocal, hQ⟩

end JainFirst.NativeInterface.V2.StripSectionChart
