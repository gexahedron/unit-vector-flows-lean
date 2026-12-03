module

public import JainFirst.Pairwise.HamiltonianImageContinuationRescaling
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
import all JainFirst.Floer.StripDomain

/-!
# Actual signed reparametrizations at either continuation boundary

The closed-edge equation is obtained by continuity from the actual open strip
equation. Both coordinates are reversed at the upper edge, so the Hamiltonian
one-form has the signed scale and the density has its square. No change of
continuation datum, boundary label, or underlying solution is used.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

open JainFirst.Unconditional.Extraction.SmallEnergy
  (upperHalf uniqueDiffOn_upperHalf uniqueDiffOn_closedStrip hasFDerivAt_affine
    mfderivWithin_comp_affine floerEnergyDensityWithin floerEnergyDensityWithin_comp_affine
    floerEnergyDensityWithin_congr_set_nhds floerEnergyDensityWithin_of_mem_nhds)

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)

/-- The signed dilation into a fixed strip face. On the upper face reversal
of both coordinates preserves the source complex orientation. -/
def continuationBoundaryScale (upper : Bool) (ε : ℝ) : ℝ :=
  if upper then -ε else ε

/-- The selected original attaching point on the fixed lower or upper face. -/
def continuationBoundaryCenter (upper : Bool) (s : ℝ) : R2 :=
  (s, if upper then 1 else 0)

/-- The actual map from boundary blow-up coordinates to the original strip. -/
def continuationBoundaryParam (upper : Bool) (s ε : ℝ) (z : R2) : R2 :=
  continuationBoundaryCenter upper s + continuationBoundaryScale upper ε • z

theorem abs_continuationBoundaryScale (upper : Bool) (ε : ℝ) :
    |continuationBoundaryScale upper ε| = |ε| := by
  cases upper <;> simp [continuationBoundaryScale]

theorem continuationBoundaryParam_mem_closedStrip (upper : Bool) (s : ℝ)
    {ε : ℝ} {z : R2} (hε : 0 ≤ ε) (hz : z ∈ upperHalf) (ht : ε * z.2 ≤ 1) :
    continuationBoundaryParam upper s ε z ∈ closedStrip := by
  have hn := mul_nonneg hε (show 0 ≤ z.2 from hz)
  cases upper
  · change 0 ≤ 0 + ε * z.2 ∧ 0 + ε * z.2 ≤ 1
    exact ⟨by linarith, by linarith⟩
  · change 0 ≤ 1 + (-ε) * z.2 ∧ 1 + (-ε) * z.2 ≤ 1
    constructor <;> linarith

theorem continuationBoundaryParam_mem_openStrip (upper : Bool) (s : ℝ)
    {ε : ℝ} {z : R2} (hε : 0 < ε) (hz : 0 < z.2) (ht : ε * z.2 < 1) :
    continuationBoundaryParam upper s ε z ∈ openStrip := by
  have hn := mul_pos hε hz
  cases upper
  · change 0 < 0 + ε * z.2 ∧ 0 + ε * z.2 < 1
    exact ⟨by linarith, by linarith⟩
  · change 0 < 1 + (-ε) * z.2 ∧ 1 + (-ε) * z.2 < 1
    constructor <;> linarith

/-- Positive scales tend to zero on every fixed closed half-disc, so all
sufficiently late maps are evaluated on the genuine closed strip there. -/
theorem eventually_mapsTo_continuationBoundaryParam (upper : Bool) (s : ℕ → ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) (r : ℝ) :
    ∀ᶠ n in atTop, MapsTo (continuationBoundaryParam upper (s n) (ε n))
      (upperHalf ∩ closedBall 0 r) closedStrip := by
  have hsmall : ∀ᶠ n in atTop, ε n * r ≤ 1 :=
    ((hε₀.mul_const r).eventually (gt_mem_nhds (by simp : (0 : ℝ) * r < 1))).mono
      fun _ hn ↦ hn.le
  filter_upwards [hsmall] with n hn z hz
  have hz' : z.2 ≤ ‖z‖ := (le_abs_self z.2).trans (norm_snd_le z)
  have hzR := hz'.trans (mem_closedBall_zero_iff.1 hz.2)
  exact continuationBoundaryParam_mem_closedStrip upper (s n) (hε n).le hz.1
    ((mul_le_mul_of_nonneg_left hzR (hε n).le).trans hn)

section Native

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "I" => 𝓘(ℝ, E)
local notation "Jchart" => TauCeti.Floer.almostComplexInChartAt I
local notation "Xchart" => form.hamiltonianVectorFieldInChartAt
local notation "H" => (fun w x ↦ D.hamiltonian (w, x))

omit [FiniteDimensional ℝ E] in
/-- The actual rescaled real trace is on the given fixed labelled brane. -/
theorem ContinuationStrip.boundaryParam_fixed_trace {L₀ L₁ : Set M}
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (side : Bool) (s ε : ℝ) {z : R2} (hz : z.2 = 0) :
    stripMap u.map (continuationBoundaryParam side s ε z) ∈ (if side then L₁ else L₀) := by
  cases side
  · simpa [continuationBoundaryParam, continuationBoundaryCenter, continuationBoundaryScale,
      stripMap, hz, show chordParameter 0 = chordStart from Subtype.ext (by simp)]
      using u.atLower (stripParameter (s + ε * z.1))
  · simpa [continuationBoundaryParam, continuationBoundaryCenter, continuationBoundaryScale,
      stripMap, hz, show chordParameter 1 = chordFinish from Subtype.ext (by simp)]
      using u.atUpper (stripParameter (s + (-ε) * z.1))

private theorem closedStrip_subset_closure_open :
    closedStrip ⊆ closure openStrip := by
  change Prod.snd ⁻¹' Icc (0 : ℝ) 1 ⊆ closure (Prod.snd ⁻¹' Ioo (0 : ℝ) 1)
  rw [← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd,
    closure_Ioo zero_ne_one]

/-- At each point of the closed strip still in the chosen target chart,
the tangential and one-sided normal derivatives satisfy the actual
coordinate continuation equation, including the Hamiltonian term on the edge. -/
theorem ContinuationStrip.closedStrip_chart_equationWithin (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output) (a : M) {z : R2}
    (hz : z ∈ closedStrip) (hza : stripMap u.map z ∈ (extChartAt I a).source) :
    let f := extChartAt I a ∘ stripMap u.map
    let L := fderivWithin ℝ f closedStrip z
    L (0, 1) = Jchart a D.targetStructure (z, f z) (L (1, 0)) + Xchart a H (z, f z) := by
  let f := extChartAt I a ∘ stripMap u.map
  let U := (stripMap u.map) ⁻¹' (extChartAt I a).source
  let V := closedStrip ∩ U
  have hU : IsOpen U := (isOpen_extChartAt_source a).preimage u.continuous_stripMap
  have hV : UniqueDiffOn ℝ V := uniqueDiffOn_closedStrip.inter hU
  have hf : ContDiffOn ℝ ∞ f V := by
    exact ((contMDiffOn_extChartAt (x := a)).comp
      (u.smooth.mono inter_subset_left)
      (fun p hp ↦ by rw [← extChartAt_source I]; exact hp.2)).contDiffOn
  have hd : ContinuousOn (fderivWithin ℝ f V) V :=
    hf.continuousOn_fderivWithin hV (by simp)
  let W : Set (R2 × E) := univ ×ˢ (chartAt E a).target
  have hJ : ContDiffOn ℝ ∞ (Jchart a D.targetStructure) W :=
    JainFirst.UREG.contDiffOn_almostComplexInChartAt D.complexStructure a
  have hX : ContDiffOn ℝ 1 (Xchart a H) W :=
    JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt form hω (by simp)
      (D.hamiltonian.contMDiff.of_le (by simp)) a
  have hm : MapsTo (fun p : R2 ↦ (p, f p)) V W := by
    intro p hp
    exact ⟨mem_univ _, by simpa [f] using (extChartAt I a).map_source hp.2⟩
  have hpair := continuousOn_id.prodMk hf.continuousOn
  have hl := hd.clm_apply (continuousOn_const (c := ((0, 1) : R2)))
  have hr := ((hJ.continuousOn.comp hpair hm).clm_apply
    (hd.clm_apply (continuousOn_const (c := ((1, 0) : R2))))).add
      (hX.continuousOn.comp hpair hm)
  have hv : openStrip ∩ U ⊆ V := fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
  have hint : EqOn (fun p ↦ fderivWithin ℝ f V p (0, 1))
      (fun p ↦ Jchart a D.targetStructure (p, f p) (fderivWithin ℝ f V p (1, 0)) +
        Xchart a H (p, f p)) (openStrip ∩ U) := by
    intro p hp
    have hN : V ∈ 𝓝 p := mem_of_superset
      (((isOpen_Ioo.preimage continuous_snd).inter hU).mem_nhds hp) hv
    have hx : stripMap u.map p ∈ (extChartAt I a).source := hp.2
    have he := u.affineRescaled_chart_equation a (0 : R2) 1 p
      (by simpa using hp.1) (by simpa using hx)
    simpa [f, Function.comp_def, fderivWithin_of_mem_nhds hN] using he
  have hcl : V ⊆ closure (openStrip ∩ U) := by
    intro p hp
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hp.2)),
      ← mem_closure_iff_nhdsWithin_neBot]
    exact closedStrip_subset_closure_open hp.1
  have heq := hint.of_subset_closure hl hr hv hcl (show z ∈ V from ⟨hz, hza⟩)
  simpa only [V, fderivWithin_inter (hU.mem_nhds hza)] using heq

omit [FiniteDimensional ℝ E] in
/-- The native coordinate derivative of the rescaling, with the exact signed
factor, on any relatively open window mapped inside the original chart. -/
theorem ContinuationStrip.boundaryParam_chart_derivative (u : ContinuationStrip D lower upper input output)
    (a : M) (side : Bool) (s ε : ℝ) {Ω : Set R2} (hΩ : IsOpen Ω)
    (hstrip : MapsTo (continuationBoundaryParam side s ε) (upperHalf ∩ Ω) closedStrip)
    (hchart : MapsTo (stripMap u.map ∘ continuationBoundaryParam side s ε)
      (upperHalf ∩ Ω) (extChartAt I a).source) {z : R2} (hz : z ∈ upperHalf ∩ Ω) :
    fderivWithin ℝ (extChartAt I a ∘ stripMap u.map ∘ continuationBoundaryParam side s ε)
        upperHalf z =
      continuationBoundaryScale side ε •
        fderivWithin ℝ (extChartAt I a ∘ stripMap u.map) closedStrip
          (continuationBoundaryParam side s ε z) := by
  let f := extChartAt I a ∘ stripMap u.map
  let A := continuationBoundaryParam side s ε
  let e := continuationBoundaryScale side ε
  let w := A z
  have hfd : DifferentiableWithinAt ℝ f closedStrip w := by
    have hm := u.smooth w (hstrip hz)
    have hwa : stripMap u.map w ∈ (chartAt E a).source := by
      rw [← extChartAt_source I]; exact hchart hz
    have ha : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I a) (stripMap u.map w) :=
      (contMDiffOn_extChartAt (x := a)).contMDiffAt
        ((chartAt E a).open_source.mem_nhds hwa)
    exact (ha.comp_contMDiffWithinAt w hm).contDiffWithinAt.differentiableWithinAt (by simp)
  have hA : HasFDerivAt A (e • ContinuousLinearMap.id ℝ R2) z :=
    hasFDerivAt_affine _ _ _
  have huniq : UniqueDiffWithinAt ℝ (upperHalf ∩ Ω) z :=
    (uniqueDiffOn_upperHalf.inter hΩ) z hz
  have h := (hfd.hasFDerivWithinAt.comp z hA.hasFDerivWithinAt hstrip).fderivWithin huniq
  rw [fderivWithin_inter (hΩ.mem_nhds hz.2)] at h
  change fderivWithin ℝ (f ∘ A) upperHalf z = e • fderivWithin ℝ f closedStrip w
  rw [h]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp

/-- The continued equation on a closed half-plane window: the Hamiltonian
term has the scaled signed time coefficient even at the boundary. -/
theorem ContinuationStrip.boundaryParam_chart_equationWithin (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output)
    (a : M) (side : Bool) (s ε : ℝ) {Ω : Set R2} (hΩ : IsOpen Ω)
    (hstrip : MapsTo (continuationBoundaryParam side s ε) (upperHalf ∩ Ω) closedStrip)
    (hchart : MapsTo (stripMap u.map ∘ continuationBoundaryParam side s ε)
      (upperHalf ∩ Ω) (extChartAt I a).source) {z : R2} (hz : z ∈ upperHalf ∩ Ω) :
    let w := continuationBoundaryParam side s ε z
    let v := extChartAt I a ∘ stripMap u.map ∘ continuationBoundaryParam side s ε
    let L := fderivWithin ℝ v upperHalf z
    L (0, 1) = Jchart a D.targetStructure (w, v z) (L (1, 0)) +
      continuationBoundaryScale side ε • Xchart a H (w, v z) := by
  dsimp only
  rw [u.boundaryParam_chart_derivative a side s ε hΩ hstrip hchart hz]
  simp only [Function.comp_apply, smul_apply, map_smul]
  simpa only [Function.comp_apply, smul_add] using congrArg
    (fun x : E ↦ continuationBoundaryScale side ε • x)
    (u.closedStrip_chart_equationWithin hω a (hstrip hz) (hchart hz))

end Native

end JainFirst.Floer
