module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PaperMarkedArea
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.MovingCenterCore
public import JainFirst.Unconditional.DiscNativeConvergence.Main
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscCompactConvergence
import all JainFirst.StripBubble3Boundary
import all JainFirst.StripBubble2Native
import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.StripDomain

/-!
# Global comparison for the supplied original strip-level disc reading

The nodes and scales in `StripDiscReading` belong to one supplied reading.
They are not chosen again. Recentring the original native strips by
`reading.node n - node` places the same marked disc at any fixed real node,
and the original scale is retained literally. Compact convergence in the
reading supplies the mixed source/sequence limits and chart jets required
by the physical no-neck theorem. The latter also uses the reading's exact
energy accounting, so this conclusion includes the insertion neck and
both infinite tails rather than just the two component windows.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue StripCompactness DiscNativeConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- Compact uniform convergence on a relatively open part of a closed
Euclidean source is locally uniform on that same part, including any
boundary inherited from the closed source. -/
theorem locallyUniformOn_of_compact_relativeClosed
    {Y : Type*} [UniformSpace Y] {S U : Set ℂ} (hS : IsClosed S)
    (hU : ∀ z ∈ S ∩ U, U ∈ 𝓝[S] z)
    {f : ℕ → ℂ → Y} {g : ℂ → Y}
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ S ∩ U →
      TendstoUniformlyOn f g atTop K) :
    TendstoLocallyUniformlyOn f g atTop (S ∩ U) := by
  intro V hV z hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hU z hz)
  let K := S ∩ closedBall z (r / 2)
  have hK : IsCompact K := (isCompact_closedBall z (r / 2)).inter_left hS
  have hKU : K ⊆ S ∩ U := by
    intro p hp
    exact ⟨hp.1, hball ⟨closedBall_subset_ball (half_lt_self hr) hp.2, hp.1⟩⟩
  refine ⟨K, inter_mem
    (mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z (half_pos hr))), ?_⟩
  exact h K hK hKU V hV

private theorem boundaryAffine_zero_eq_sideNode (upper : Bool) (s : ℝ) :
    boundaryAffine upper s 1 0 = sideNode upper + (s : ℂ) := by
  cases upper <;> simp [boundaryAffine, sideNode, DiscFaceBuildings.sideTime, add_comm]

private theorem boundaryAffine_realProd (upper : Bool) (s ε : ℝ) (z : ℂ) :
    ((boundaryAffine upper s ε z).re, (boundaryAffine upper s ε z).im) =
      rescaledPoint upper s ε z := by
  cases upper <;> simp [boundaryAffine, rescaledPoint]

section OriginalReading

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁} {upper : Bool}

/-- The complete original reading, including its exact energy clause,
implies the global compactified-square comparison. The same native strips,
marked disc, full chord, retained nodes and retained scales occur on both
sides, and convergence holds along the whole sequence. -/
theorem nativeWholeSquareClose_of_originalReading
    (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDiscrete : IsDiscrete (L₀ ∩ chordFlow D 0 1 ⁻¹' L₁))
    (d : AttachedDisc x upper)
    (w : ℕ → {v : Strip D x x // v.Nonstationary})
    (reading : StripDiscReading I x upper
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) (d.disc.area form) w)
    (node : ℝ) :
    Tendsto (fun n ↦ dist ((w n).val.longitudinalShift (reading.node n - node)).map
      (compactifiedMap hω.isNondegenerate d node (reading.scale_pos n))) atTop (𝓝 0) := by
  subst L₀
  subst L₁
  let u (n : ℕ) := (w n).val.longitudinalShift (reading.node n - node)
  let v (z : ℂ) := d.disc ((d.mark : ℂ) * standardCayley z)
  have hClosed : IsClosed complexStrip := isClosed_Icc.preimage Complex.continuous_im
  have hHP : IsClosed upperHalfPlane := isClosed_le continuous_const Complex.continuous_im
  have hRoot : TendstoLocallyUniformlyOn
      (fun n p ↦ (w n).val.complexMap (p + (reading.node n : ℂ)))
      (chordStationaryStrip D x).complexMap atTop (complexStrip \ {sideNode upper}) := by
    apply locallyUniformOn_of_compact_relativeClosed
      (U := ({sideNode upper} : Set ℂ)ᶜ) hClosed
    · intro z hz
      exact mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hz.2)
    · intro K hK hKS
      apply reading.root.1 K hK
      intro z hz
      refine ⟨(hKS hz).1, ?_⟩
      intro hznode
      apply (hKS hz).2
      simpa only [Finset.coe_singleton] using hznode
  have hShift : MapsTo (fun z : ℂ ↦ z - (node : ℂ))
      (complexStrip \ {boundaryAffine upper node 1 0})
      (complexStrip \ {sideNode upper}) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hzi := hz.1
      change z.im ∈ Icc (0 : ℝ) 1 at hzi
      change (z - (node : ℂ)).im ∈ Icc (0 : ℝ) 1
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hzi
    · intro heq
      apply hz.2
      rw [mem_singleton_iff] at heq ⊢
      rw [boundaryAffine_zero_eq_sideNode]
      exact (sub_eq_iff_eq_add).1 heq
  have hBody : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      (chordStationaryStrip D x).complexMap atTop
      (complexStrip \ {boundaryAffine upper node 1 0}) := by
    have h := hRoot.comp (fun z : ℂ ↦ z - (node : ℂ)) hShift
      (continuous_id.sub continuous_const).continuousOn
    convert h using 1
    · funext n z
      change ((w n).val.longitudinalShift (reading.node n - node)).complexMap z = _
      rw [Strip.longitudinalShift_complexMap]
      congr 1
      push_cast
      ring
    · funext z
      change x.val (chordParameter z.im) = x.val (chordParameter (z - (node : ℂ)).im)
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hRescaled (n : ℕ) :
      (u n).complexMap ∘ boundaryAffine upper node (reading.scale n) =
        (fun z ↦ stripMap (w n).val.map
          (rescaledPoint upper (reading.node n) (reading.scale n) z)) := by
    funext z
    change ((w n).val.longitudinalShift (reading.node n - node)).complexMap
      (boundaryAffine upper node (reading.scale n) z) = _
    rw [Strip.longitudinalShift_complexMap, boundaryAffine_add_longitudinal,
      show node + (reading.node n - node) = reading.node n by ring]
    change stripMap (w n).val.map
      ((boundaryAffine upper (reading.node n) (reading.scale n) z).re,
        (boundaryAffine upper (reading.node n) (reading.scale n) z).im) = _
    rw [boundaryAffine_realProd]
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v upperHalfPlane :=
    (actualMarkedDisc_halfPlane_smooth_area d).1
  have hValue : ∀ z ∈ upperHalfPlane,
      Tendsto (fun p : ℕ × ℂ ↦ (u p.1).complexMap
        (boundaryAffine upper node (reading.scale p.1) p.2))
        (atTop ×ˢ 𝓝[upperHalfPlane] z) (𝓝 (v z)) := by
    intro z hz
    have h := NativeLimitUniqueness.mixedValues_of_compact_closed hHP
      reading.disc_conv.1 hv.continuousOn z hz
    apply h.congr
    intro p
    exact (congrFun (hRescaled p.1) p.2).symm
  have hJets : ∀ q k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘
        (u n).complexMap ∘ boundaryAffine upper node (reading.scale n)) upperHalfPlane)
      (iteratedFDerivWithin ℝ k (extChartAt I q ∘ v) upperHalfPlane)
      atTop (upperHalfPlane ∩ v ⁻¹' (extChartAt I q).source) := by
    intro q k
    apply locallyUniformOn_of_compact_relativeClosed hHP
    · intro z hz
      exact (hv.continuousOn z hz.1).preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source q).mem_nhds hz.2)
    · intro K hK hKS
      have h := reading.disc_conv.2 K hK (hKS.trans inter_subset_left) q
        (fun z hz ↦ (hKS hz).2) k
      convert h using 1
      · funext n
        congr 1
        exact congrArg (fun f ↦ extChartAt I q ∘ f) (hRescaled n)
      · rfl
  have hTotal : Tendsto (fun n ↦ (u n).energy) atTop (𝓝 (d.disc.area form)) := by
    simpa only [u, Strip.longitudinalShift_energy] using reading.energy
  exact nativeWholeSquareClose_of_originalMarkedDiscArea hω he he' hj₀ hj₁ hDiscrete
    d u node reading.scale_pos reading.scale_tendsto hBody hValue hJets hTotal

/-- The retained reading may state its energy as the paper's named area
constant. Identifying that constant with the area of the same attached
disc changes none of the reading's nodes, scales or native strips. -/
theorem nativeWholeSquareClose_of_retainedReading
    (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDiscrete : IsDiscrete (L₀ ∩ chordFlow D 0 1 ⁻¹' L₁))
    (d : AttachedDisc x upper)
    (w : ℕ → {v : Strip D x x // v.Nonstationary}) {area : ℝ}
    (reading : StripDiscReading I x upper
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) area w)
    (hArea : d.disc.area form = area) (node : ℝ) :
    Tendsto (fun n ↦ dist ((w n).val.longitudinalShift (reading.node n - node)).map
      (compactifiedMap hω.isNondegenerate d node (reading.scale_pos n))) atTop (𝓝 0) := by
  subst area
  exact nativeWholeSquareClose_of_originalReading hω he he' hj₀ hj₁ hL₀ hL₁
    hDiscrete d w reading node

end OriginalReading

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.locallyUniformOn_of_compact_relativeClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.locallyUniformOn_of_compact_relativeClosed

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_originalReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_originalReading

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_retainedReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_retainedReading
