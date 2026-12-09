module

public import JainFirst.Native.StripLocalPhaseQuotient
public import JainFirst.Native.StripAnalysis.SliceIndex
public import JainFirst.PolygonFredholmSlice
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.Data
import all JainFirst.NativeInterface.V2.Analysis

/-!
# Forward local families and the index of an isolated strip

A continuous injective realization of nearby completed zeros suffices to
compare a linear phase slice with the native translation quotient. The
realization need not contain an open set of native strips.

If the native orbit is isolated, the sliced completed zero is isolated.
Surjectivity of the Fredholm derivative and a normalized kernel vector
then give full index one. The kernel vector is an explicit hypothesis;
the topology of the native quotient does not construct its weighted jet.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

namespace JainFirst.NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : PairData (form := form)) {L₀ L₁ : Set M}
  (input output : Chord A L₀ L₁)
  {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Zero Y]

local notation "Native" => Subtype (fun u : NativeInterface.Strip input output ↦ Floer.Strip.Nonstationary u)
local notation "Maps" => C(Floer.ChordInterval × Floer.ChordInterval, M)

/-- Restrict a forward realization to the actual native phase slice.
Only continuity and injectivity of the realization are required. -/
theorem exists_stripPhase_forwardSlice
    (u : Native) (map : W → Maps) (sec : W → Y)
    (N : Set W) (hN : IsOpen N) (hN₀ : 0 ∈ N) (hMapCont : ContinuousOn map N)
    (r : {b : W // b ∈ N ∧ sec b = 0} → Native)
    (hr : Continuous r) (hrInj : Injective r) (hrMap : ∀ b, (r b).val.map = map b.val)
    (hr₀ : ∃ b, b.val = 0 ∧ r b = u)
    (slice : W →L[ℝ] ℝ) (F : ℝ → Maps → ℝ)
    (hF : Continuous (uncurry F))
    (hD : Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ F a p.2) p.1))
    (hF₀ : F 0 u.val.map = 0) (hD₀ : 0 < deriv (fun a ↦ F a u.val.map) 0)
    (hShift : ∀ a m, F a m = F 0 (Floer.compactStripShift a m))
    (O : Set Maps) (hO : IsOpen O) (hO₀ : u.val.map ∈ O)
    (hRead : ∀ b ∈ N, map b ∈ O → F 0 (map b) = slice b) :
    ∃ N' : Set W, IsOpen N' ∧ 0 ∈ N' ∧ N' ⊆ N ∧
      ∃ r' : {b : W // b ∈ N' ∧ sec b = 0} → Native,
        Continuous r' ∧ Injective r' ∧ (∀ b, (r' b).val.map = map b.val) ∧
        (∃ b, b.val = 0 ∧ r' b = u) ∧
        Continuous (fun b : {b : slice.ker // b.val ∈ N' ∧ sec b.val = 0} ↦
          stripPoint A input output (r' ⟨b.val.val, b.property⟩)) ∧
        Injective (fun b : {b : slice.ker // b.val ∈ N' ∧ sec b.val = 0} ↦
          stripPoint A input output (r' ⟨b.val.val, b.property⟩)) := by
  let m (v : Native) : Maps := v.val.map
  have hReadMap : IsInducing (fun v : NativeInterface.Strip input output ↦ v.map) :=
    IsInducing.induced _
  have hNative : IsInducing (Subtype.val : Native → NativeInterface.Strip input output) :=
    IsInducing.induced _
  have hmInd : IsInducing m := hReadMap.comp hNative
  let W₀ := m ⁻¹' O
  have hW₀ : IsOpen W₀ := hO.preimage hmInd.continuous
  obtain ⟨W', hW', huW', hW'W₀, hQuotient⟩ :=
    exists_stripPhase_openSlice A input output u F hF hD hF₀ hD₀ hShift W₀ hW₀ hO₀
  obtain ⟨Ω, hΩ, hΩW⟩ := hmInd.isOpen_iff.mp hW'
  let N' := N ∩ map ⁻¹' Ω
  have hN' : IsOpen N' := hMapCont.isOpen_inter_preimage hN hΩ
  obtain ⟨b₀, hb₀, hru⟩ := hr₀
  have hMap0 : map 0 = u.val.map := by simpa only [hb₀, hru] using (hrMap b₀).symm
  have huΩ : m u ∈ Ω := show u ∈ m ⁻¹' Ω from hΩW.symm ▸ huW'
  have hN'₀ : 0 ∈ N' := by
    refine ⟨hN₀, ?_⟩
    change map 0 ∈ Ω
    rw [hMap0]
    exact huΩ
  let Z : Set W := {b | b ∈ N' ∧ sec b = 0}
  let Z₀ : Set W := {b | b ∈ N ∧ sec b = 0}
  have hZSub : Z ⊆ Z₀ := fun _ hb ↦ ⟨hb.1.1, hb.2⟩
  let r' := r ∘ Set.inclusion hZSub
  have hr' : Continuous r' := hr.comp (continuous_inclusion hZSub)
  have hr'Inj : Injective r' := hrInj.comp (Set.inclusion_injective hZSub)
  have hMap (b : Z) : m (r' b) = map b.val := hrMap (Set.inclusion hZSub b)
  have hInW (b : Z) : r' b ∈ W' := by
    rw [← hΩW]
    change m (r' b) ∈ Ω
    rw [hMap b]
    exact b.property.1.2
  have hRead' (b : Z) : F 0 (map b.val) = slice b.val := by
    apply hRead b.val b.property.1.1
    have hmem : m (r' b) ∈ O := hW'W₀ (hInW b)
    rwa [hMap b] at hmem
  let Zs := {b : slice.ker // b.val ∈ N' ∧ sec b.val = 0}
  let into (b : Zs) : Z := ⟨b.val.val, b.property⟩
  have hInto : Continuous into :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hIntoInj : Injective into := by
    intro b c h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Z ↦ z.val) h))
  let Wphase := W' ∩ {v : Native | F 0 v.val.map = 0}
  have hPhase (b : Zs) : F 0 (r' (into b)).val.map = 0 := by
    change F 0 (m (r' (into b))) = 0
    rw [hMap, hRead']
    exact b.val.property
  let rphase (b : Zs) : Wphase := ⟨r' (into b), hInW (into b), hPhase b⟩
  have hRphase : Continuous rphase := (hr'.comp hInto).subtype_mk _
  have hRphaseInj : Injective rphase := by
    intro b c h
    exact hIntoInj (hr'Inj (congrArg Subtype.val h))
  let z₀ : Z := ⟨0, hN'₀, hb₀ ▸ b₀.property.2⟩
  have hz₀ : Set.inclusion hZSub z₀ = b₀ := Subtype.ext hb₀.symm
  have hr'u : r' z₀ = u := by simpa only [r', comp_apply, hz₀] using hru
  exact ⟨N', hN', hN'₀, inter_subset_left, r', hr', hr'Inj, hMap,
    ⟨z₀, rfl, hr'u⟩, hQuotient.continuous.comp hRphase,
    hQuotient.injective.comp hRphaseInj⟩

end JainFirst.NativeInterface.V2

namespace JainFirst.Native.StripAnalysis

variable {W Y Q : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [TopologicalSpace Q]

/-- An isolated quotient point has full Fredholm index one if nearby
sliced zeros map continuously and injectively to that quotient. -/
theorem stripIndex_eq_one_of_forward_slice
    {sec : W → Y} {N : Set W} (hN : IsOpen N) (hN₀ : 0 ∈ N)
    (hsec : ContDiffOn ℝ 1 sec N) (hzero : sec 0 = 0)
    (slice : W →L[ℝ] ℝ) (D : W →L[ℝ] Y) (hD : HasFDerivAt sec D 0)
    (orbit : W) (hNorm : slice orbit = 1) (hKernel : D orbit = 0)
    (hFred : D.IsFredholm) (hOnto : Surjective D)
    (q : {b : slice.ker // b.val ∈ N ∧ sec b.val = 0} → Q)
    (hq : Continuous q) (hqInj : Injective q)
    (hiso : IsOpen ({q ⟨⟨0, map_zero slice⟩, hN₀, hzero⟩} : Set Q)) :
    D.index = 1 := by
  let z₀ : {b : slice.ker // b.val ∈ N ∧ sec b.val = 0} :=
    ⟨⟨0, map_zero slice⟩, hN₀, hzero⟩
  have hSopen : IsOpen (q ⁻¹' {q z₀}) := hiso.preimage hq
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hSopen
  obtain ⟨Ω, hΩ, hΩeq⟩ := isOpen_induced_iff.mp hV
  have hzV : z₀.val ∈ V := by
    have : z₀ ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]
      exact mem_singleton _
    exact this
  have hzΩ : (0 : W) ∈ Ω := by
    have : z₀.val ∈ Subtype.val ⁻¹' Ω := by
      rw [hΩeq]
      exact hzV
    exact this
  have hIsolated : ∀ᶠ y in 𝓝 (0 : W), sec y = 0 → slice y = 0 → y = 0 := by
    filter_upwards [hN.mem_nhds hN₀, hΩ.mem_nhds hzΩ] with y hyN hyΩ hy0 hys
    let b : {b : slice.ker // b.val ∈ N ∧ sec b.val = 0} := ⟨⟨y, hys⟩, hyN, hy0⟩
    have hbV : b.val ∈ V := by
      have : b.val ∈ Subtype.val ⁻¹' Ω := hyΩ
      rwa [hΩeq] at this
    have hbq : q b = q z₀ := by
      have : b ∈ Subtype.val ⁻¹' V := hbV
      rwa [hVeq] at this
    exact congrArg (fun z : {b : slice.ker // b.val ∈ N ∧ sec b.val = 0} ↦ z.val.val)
      (hqInj hbq)
  obtain ⟨hReal, hSurj⟩ :=
    stripIndexRealization_of_normalized_kernel D slice orbit hNorm hKernel hFred
  obtain ⟨-, -, -, -, hSfred, hIndex, -⟩ := hReal
  have : CompleteSpace slice.ker := slice.isClosed_ker.completeSpace_coe
  have hStrict : HasStrictFDerivAt sec D 0 := by
    have h := (hsec.contDiffAt (hN.mem_nhds hN₀)).hasStrictFDerivAt_fderiv (by simp)
    rwa [hD.fderiv] at h
  have hSstrict : HasStrictFDerivAt (fun b : slice.ker ↦ sec b.val)
      (D.comp slice.ker.subtypeL) 0 :=
    hStrict.comp 0 slice.ker.subtypeL.hasStrictFDerivAt
  have hLocal : ∀ᶠ b : slice.ker in 𝓝 0, sec b.val = sec (0 : W) → b = 0 := by
    filter_upwards [(continuous_subtype_val.tendsto (0 : slice.ker)).eventually hIsolated]
      with b hb heq
    exact Subtype.ext (hb (heq.trans hzero) b.property)
  have hZero := JainFirst.PolygonFredholm.index_eq_zero_of_isolated_level hSstrict
    hSfred (hSurj hOnto) ⟨{b : slice.ker | sec b.val = sec (0 : W) → b = 0},
      hLocal, fun b hb heq ↦ hb heq⟩
  omega

end JainFirst.Native.StripAnalysis
