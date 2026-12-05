module

public import JainFirst.Pairwise.NativeSelectedStageProfileMatching
public import JainFirst.Pairwise.TrineHeightCriticalClassMass
public import JainFirst.Floer.NativeStripFiniteNeckCloseness
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Full original punctured-body convergence at an ordinary-stage disc

Vanishing original energy outside a fixed neighbourhood of the concentration
point controls both entire outer tails. Together with the selected local
convergence, this gives uniform comparison on the original compact square
away from its attaching point. The principal strip is the stationary
Hamiltonian chord, which need not be constant in transverse time. The actual
ordinary member, stage, whole end chords and supplied sequence are retained.
No neck-closeness or compactified-body premise is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeStageDiscBody

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 StripCompactness
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Darts" => Dart E
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "C" s => nativeStageBrane s
local notation "hω" => sphereProductForm_isSymplectic Darts

private theorem critical_window_subset_away (z₀ : ℂ) (s : ℝ)
    (hs : s ≤ z₀.re - 4 ∨ z₀.re + 4 ≤ s) :
    affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2) ⊆ (ball z₀ 1)ᶜ := by
  rintro z ⟨y, hy, rfl⟩
  have hyRe : |y.re| ≤ 2 := (Complex.abs_re_le_norm y).trans
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy.2)
  have hRe : 1 ≤ |((s : ℂ) + (1 : ℝ) • y - z₀).re| := by
    simp only [one_smul, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    rcases hs with hs | hs
    · have h : s + y.re - z₀.re ≤ -2 := by
        linarith only [hs, (abs_le.1 hyRe).2]
      exact le_trans (by linarith only [h]) (neg_le_abs _)
    · have h : 2 ≤ s + y.re - z₀.re := by
        linarith only [hs, (abs_le.1 hyRe).1]
      exact le_trans (by linarith only [h]) (le_abs_self _)
  simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm] using
    not_lt_of_ge (hRe.trans (Complex.abs_re_le_norm _))

/-- Physical local convergence and vanishing mass outside the concentration
point give punctured convergence on the complete native compact square,
including both infinite strip ends. There is no supplied tail-closeness
or class-conservation hypothesis. -/
theorem ordinaryStage_compact_body_of_exterior_mass
    {axes : Darts → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {s : Finset E}
    {input output : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)}
    (u : ℕ → Strip (P.data s) input output) (v : Strip (P.data s) input output)
    (hv : StationaryStrip (P.data s) v) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (z₀ : ℂ)
    (hConv : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      v.complexMap atTop (complexStrip \ {z₀}))
    (hMass : Tendsto (fun n ↦ ∫ z in (ball z₀ 1)ᶜ, (u n).complexDensity z)
      atTop (𝓝 0)) :
    ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter z₀.re, chordParameter z₀.im) →
        dist ((u n).map z) (v.map z) < η := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (C s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (C s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (C s).model ∞ (C s).carrier := (nativeStageBrane_valid s).1
  have hnd := stageNondegenerate G φ axes F aL P s
  let a := z₀.re - 4
  let b := z₀.re + 4
  have hLocal (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ s : ℝ,
      (s ≤ a ∨ b ≤ s) → (u n).longitudinalWindowMass s 2 < η := by
    filter_upwards [hMass.eventually (gt_mem_nhds hη)] with n hn s hs
    have hle := setIntegral_mono_set (u n).integrable_complexDensity.integrableOn
      (Eventually.of_forall (u n).complexDensity_nonneg)
      (Eventually.of_forall (critical_window_subset_away z₀ s hs))
    exact hle.trans_lt hn
  have hL₀ : G.vertexConstraint = range (B).embedding := (range_vertexBraneParam G φ).symm
  have hL₁ : edgeStage s = range (C s).embedding := (range_nativeStageParam s).symm
  have hWidth (core : Set ℝ) (S : Set CI)
      (hS : ∀ s, stripParameter s ∈ S → s ∈ core)
      (hcore : ∀ s ∈ core, s ≤ a ∨ b ≤ s) :=
    inverse_flow_width_on_compact_neck (hω).isNondegenerate u (fun _ ↦ core) (fun _ ↦ S)
      (fun _ ↦ hS)
      (hamiltonianStrip_inverse_flow_width_of_local_mass (sphereProductInclusion_isometry Darts)
        (sphereProductInclusion_isImmersion Darts) hω hnd.1 hnd.2.1 hL₀ hL₁ u hA
        (fun η hη ↦ (hLocal η hη).mono fun n hn s hs ↦ hn s (hcore s hs)))
  obtain ⟨hLeft, hRight⟩ := hamiltonianStrip_eventually_exterior_close_of_inverse_flow_width
    (hω).isNondegenerate (hL₀ ▸ isCompact_range hnd.1.isEmbedding.continuous)
    ((hL₁ ▸ isCompact_range hnd.2.1.isEmbedding.continuous).isClosed)
    (ordinaryStage_chordInitial_discrete G φ P s) u
    (fun _ ↦ stripParameter a) (fun _ ↦ stripParameter b)
    (hWidth (Iic a) (Iic (stripParameter a))
      (fun _ hs ↦ stripParameter_strictMono.le_iff_le.mp hs) (fun _ hs ↦ Or.inl hs))
    (hWidth (Ici b) (Ici (stripParameter b))
      (fun _ hs ↦ stripParameter_strictMono.le_iff_le.mp hs) (fun _ hs ↦ Or.inr hs))
  intro ρ hρ η hη
  let q : Square := (stripParameter z₀.re, chordParameter z₀.im)
  let j (st : ℝ × CI) : ℂ := (st.1 : ℂ) + (st.2 : ℝ) • Complex.I
  let c (st : ℝ × CI) : Square := (stripParameter st.1, st.2)
  have hj : Continuous j := (Complex.continuous_ofReal.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
  have hc : Continuous c := (continuous_stripParameter.comp continuous_fst).prodMk continuous_snd
  let S : Set (ℝ × CI) := (Icc a b ×ˢ univ) ∩ {st | ρ ≤ dist (c st) q}
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_univ).inter_right
    (isClosed_le continuous_const (hc.dist continuous_const))
  have hMap : MapsTo j S (complexStrip \ {z₀}) := by
    intro st hst
    have hRe : (j st).re = st.1 := by simp [j]
    have hIm : (j st).im = (st.2 : ℝ) := by simp [j]
    refine ⟨by change (j st).im ∈ Icc 0 1; rw [hIm]; exact st.2.property, ?_⟩
    intro he
    have heq : j st = z₀ := Set.mem_singleton_iff.mp he
    have hq : c st = q := by
      apply Prod.ext
      · exact congrArg stripParameter ((hRe.symm.trans (congrArg Complex.re heq)))
      · change st.2 = chordParameter z₀.im
        rw [← heq, hIm]
        exact (projIcc_of_mem zero_le_one st.2.property).symm
    have hdist : ρ ≤ 0 := by
      have h := hst.2
      change ρ ≤ dist (c st) q at h
      simpa only [hq, dist_self] using h
    exact (not_le_of_gt hρ) hdist
  have hBody := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).1
    (hConv.comp j hMap hj.continuousOn)
  have hRead {x y : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)}
      (w : Strip (P.data s) x y) (s : ℝ) (t : CI) : w.complexMap (j (s,t)) = w.map (stripParameter s,t) := by
    have hJ : Complex.equivRealProdCLM (j (s,t)) = (s,(t : ℝ)) := by
      change ((j (s,t)).re, (j (s,t)).im) = _
      ext <;> simp [j]
    change stripMap w.map (Complex.equivRealProdCLM (j (s,t))) = _
    rw [hJ]
    change w.map (stripParameter s, chordParameter (t : ℝ)) = _
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  filter_upwards [hLeft η hη, hRight η hη,
    Metric.tendstoUniformlyOn_iff.1 hBody η hη] with n hnL hnR hnB z hz
  by_cases hL : z.1 ≤ stripParameter a
  · have h := hnL z.1 hL z.2
    have hvOut : v.map z = output.val z.2 := by
      rw [hv, stationaryStrip_endpoints (P.data s) v hv]
    simpa only [hvOut] using h
  by_cases hR : stripParameter b ≤ z.1
  · rw [hv z]
    exact hnR z.1 hR z.2
  rcases param_cases z.1 with h0 | h1 | ⟨s, hs⟩
  · exact (hL (h0 ▸ (stripParameter a).property.1)).elim
  · exact (hR (h1 ▸ (stripParameter b).property.2)).elim
  have hsA : a ≤ s := (stripParameter_strictMono.le_iff_le).1 (by simpa only [← hs] using (le_of_not_ge hL))
  have hsB : s ≤ b := (stripParameter_strictMono.le_iff_le).1 (by simpa only [← hs] using (le_of_not_ge hR))
  have hMem : (s,z.2) ∈ S := ⟨⟨⟨hsA,hsB⟩,mem_univ _⟩, by
    change ρ ≤ dist (stripParameter s,z.2) q
    rw [← hs]
    exact hz⟩
  have h := hnB (s,z.2) hMem
  simp only [Function.comp_apply, hRead] at h
  rw [← hs] at h
  rwa [dist_comm] at h

end JainFirst.Pairwise.NativeStageDiscBody
