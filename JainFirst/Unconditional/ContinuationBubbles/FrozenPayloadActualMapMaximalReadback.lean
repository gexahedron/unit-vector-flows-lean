module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalJets
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapesMaximal
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionCore

/-! Literal physical maps on the original subsequence, with their
native local jets off actual finite collapsed sites. Neither the
graph gauge nor a chart-deleted domain replaces those maps. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StableExtraction ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "Ic" => 𝓘(ℝ,ℂ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- The original continuation strip itself evaluated at the literal
signed affine point of the chart. The selected horizontal shift is
already included in the physical affine centre. -/
def nativeOriginalPhysicalAffineMap
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (c : ℕ → ℂ) (r : ℕ → ℝ) (n : ℕ) (z : ℂ) : M :=
  stripMap (u (σ n)).map (L (planeRescale (c n) (r n) z))

/-- Complete native convergence of the original physical rescalings
on good compact windows. Canonical jets use the full closed original
chart source even at a genuine real edge. -/
structure NativePhysicalAffineMapReadback
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (c : ℕ → ℂ) (r : ℕ → ℝ) (v : ℂ → M) (S : Set ℂ) (Z : Finset ℂ) : Prop where
  smooth : ContMDiffOn Ic I ∞ v (S \ (Z : Set ℂ))
  values : TendstoLocallyUniformlyOn (nativeOriginalPhysicalAffineMap u σ c r) v atTop
    (S \ (Z : Set ℂ))
  jets : ∀ (q : M) (k : ℕ), TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘ nativeOriginalPhysicalAffineMap u σ c r n) S)
    (iteratedFDerivWithin ℝ k (extChartAt I q ∘ v) S) atTop
    ((S \ (Z : Set ℂ)) ∩ v ⁻¹' (extChartAt I q).source)

variable {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ} {Z Z' : Finset ℂ}

theorem NativePhysicalAffineMapReadback.refine
    (h : NativePhysicalAffineMapReadback u σ c r v S Z) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    NativePhysicalAffineMapReadback u (σ ∘ ρ) (c ∘ ρ) (r ∘ ρ) v S Z :=
  ⟨h.smooth,level_window_convergence_subsequence h.values hρ,
    fun q k ↦ level_window_convergence_subsequence (h.jets q k) hρ⟩

theorem NativePhysicalAffineMapReadback.enlarge_exceptions
    (h : NativePhysicalAffineMapReadback u σ c r v S Z) (hZ : Z ⊆ Z') :
    NativePhysicalAffineMapReadback u σ c r v S Z' := by
  have hSub : S \ (Z' : Set ℂ) ⊆ S \ (Z : Set ℂ) :=
    sdiff_subset_sdiff_right (show (Z : Set ℂ) ⊆ Z' from hZ)
  exact ⟨h.smooth.mono hSub,h.values.mono hSub,
    fun q k ↦ (h.jets q k).mono (inter_subset_inter_left _ hSub)⟩

section GraphTransport

variable {F H' N W : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [MetricSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [UniformSpace W]
  [FiniteDimensional ℝ E]

/-- Use the actual graph readout on the good native windows, with no
new subsequence. A local comparison cutoff can be removed because it
agrees pointwise with the original strip on that same window. -/
theorem nativePhysicalAffineMapReadback_of_graph_jets
    {P : N → M} (hP : ContMDiff I' I ∞ P) {e : N → W} (he : IsEmbedding e)
    {w : ℕ → ℂ → N} {Γ : ℂ → N}
    (hClosed : IsClosed S) (hConvex : Convex ℝ S)
    (hSU : UniqueDiffOn ℝ S) (hThick : S ⊆ closure (interior S))
    (hSm : ∀ x ∈ S \ (Z : Set ℂ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ContMDiffOn Ic I' ∞ (w n) (S ∩ ball x R))
    (hΓ : ContMDiffOn Ic I' ∞ Γ (S \ (Z : Set ℂ)))
    (hVal : TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ Γ) atTop (S \ (Z : Set ℂ)))
    (hJets : ∀ q k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I' q ∘ w n) S)
      (iteratedFDerivWithin ℝ k (extChartAt I' q ∘ Γ) S) atTop
      ((S \ (Z : Set ℂ)) ∩ Γ ⁻¹' (extChartAt I' q).source))
    (hRead : ∀ x ∈ S \ (Z : Set ℂ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      EqOn (P ∘ w n) (nativeOriginalPhysicalAffineMap u σ c r n) (S ∩ ball x R)) :
    NativePhysicalAffineMapReadback u σ c r (P ∘ Γ) S Z := by
  let V := S \ (Z : Set ℂ)
  have hJoint (x : ℂ) (hx : x ∈ V) :
      Tendsto (fun y : ℕ × ℂ ↦ w y.1 y.2) (atTop ×ˢ 𝓝[V] x) (𝓝 (Γ x)) := by
    apply he.isInducing.tendsto_nhds_iff.2
    have hvLim : Tendsto (fun y : ℕ × ℂ ↦ e (Γ y.2)) (atTop ×ˢ 𝓝[V] x) (𝓝 (e (Γ x))) :=
      (he.continuous.comp_continuousOn hΓ.continuousOn x hx).tendsto.comp tendsto_snd
    exact Uniform.tendsto_nhds_right.2 ((Uniform.tendsto_nhds_right.1 hvLim).uniformity_trans
      (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hVal x hx))
  have hV : TendstoLocallyUniformlyOn w Γ atTop V := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    exact (((hΓ.continuousOn x hx).tendsto.comp tendsto_snd).prodMk_nhds (hJoint x hx)).mono_right
      (nhds_le_uniformity (Γ x))
  refine ⟨hP.comp_contMDiffOn hΓ,?_,?_⟩
  · rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have hVal' := (hP.continuous.tendsto (Γ x)).comp (hJoint x hx)
    obtain ⟨R,hR,hR'⟩ := hRead x hx
    have hN : V ∩ ball x R ∈ 𝓝[V] x :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ hR))
    have hRaw : Tendsto (fun y : ℕ × ℂ ↦ nativeOriginalPhysicalAffineMap u σ c r y.1 y.2)
        (atTop ×ˢ 𝓝[V] x) (𝓝 ((P ∘ Γ) x)) := by
      apply hVal'.congr'
      filter_upwards [hR'.prod_mk hN] with y hy
      exact hy.1 ⟨hy.2.1.1,hy.2.2⟩
    have hCont := (hP.continuous.comp_continuousOn hΓ.continuousOn x hx).tendsto.comp (tendsto_snd (f := atTop (α := ℕ)))
    exact (hCont.prodMk_nhds hRaw).mono_right (nhds_le_uniformity ((P ∘ Γ) x))
  · intro q
    apply tendstoLocallyUniformlyOn_within_jets_congr_local (S := S)
      (T := V ∩ (P ∘ Γ) ⁻¹' (extChartAt I q).source) (fun _ hz ↦ hz.1.1)
    · intro x hx
      obtain ⟨R,hR,hRead'⟩ := hRead x hx.1
      exact ⟨R,hR,hRead'.mono fun _ hn z hz ↦ congrArg (extChartAt I q) (hn hz)⟩
    · exact rescaled_graph_jets_readback_off_finite hP Z.finite_toSet hClosed hConvex hSU hThick
        hSm hΓ hV hJets q

end GraphTransport

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativePhysicalAffineMapReadback_of_graph_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativePhysicalAffineMapReadback_of_graph_jets
