module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CompareAnnulus
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.Exterior
public import JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.StripBubble3Boundary
import all JainFirst.Floer.StripDomain

/-! Compact convergence away from the node and the two exact original
chord tails control the whole macroscopic exterior in native coordinates. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

private theorem insertionStripParameter_mono : Monotone stripParameter := by
  have h : StrictMono stripParameterHomeomorph := by
    refine stripParameterHomeomorph.continuous.strictMono_of_inj_boundedOrder ?_
      stripParameterHomeomorph.injective
    rw [stripParameterHomeomorph_bot, stripParameterHomeomorph_top]
    exact zero_le_one
  intro a b hab
  simpa only [stripParameterHomeomorph_coe] using h.monotone (EReal.coe_le_coe_iff.mpr hab)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
theorem nativePhysicalExteriorCloseToChord
    (u : ℕ → Strip D x x) (upper : Bool) (s L : ℝ)
    (hBody : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      (chordStationaryStrip D x).complexMap atTop (complexStrip \ {boundaryAffine upper s 1 0}))
    (hLeft : ∀ η > 0, ∀ᶠ n in atTop, ∀ σ ≤ stripParameter (-L), ∀ τ : ChordInterval,
      dist ((u n).map (σ,τ)) (x.val τ) < η)
    (hRight : ∀ η > 0, ∀ᶠ n in atTop, ∀ σ ≥ stripParameter L, ∀ τ : ChordInterval,
      dist ((u n).map (σ,τ)) (x.val τ) < η) :
    ∀ b > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ closedStrip,
      b ≤ ‖sideCoordinate upper s p‖ →
      dist (stripMap (u n).map p) (x.val (chordParameter p.2)) < η := by
  intro b hb η hη
  let j (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let K : Set (ℝ × ℝ) := (Icc (-L) L ×ˢ Icc 0 1) ∩ {p | b ≤ ‖sideCoordinate upper s p‖}
  have hj : Continuous j := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (sideCoordinate_contDiff upper s).continuous.norm)
  have hMap : MapsTo j K (complexStrip \ {boundaryAffine upper s 1 0}) := by
    intro p hp
    refine ⟨?_,?_⟩
    · change (j p).im ∈ Icc (0 : ℝ) 1
      simpa only [j,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,zero_mul,mul_zero,mul_one,add_zero,zero_add] using hp.1.2
    · intro heq
      have axis : boundaryAffine upper s 1 (sideCoordinate upper s p) =
          boundaryAffine upper s 1 0 :=
        (boundaryAffine_sideCoordinate_readback upper s p).trans (mem_singleton_iff.1 heq)
      have hs : sideCoordinate upper s p = 0 := by
        cases upper <;> simpa [boundaryAffine] using axis
      have h := hp.2
      change b ≤ ‖sideCoordinate upper s p‖ at h
      rw [hs,norm_zero] at h
      exact (not_le_of_gt hb) h
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hBody.comp j hMap hj.continuousOn)
  filter_upwards [hLeft η hη,hRight η hη, Metric.tendstoUniformlyOn_iff.1 hU η hη]
    with n hnLeft hnRight hnMid p hp hRad
  by_cases h₁ : p.1 ≤ -L
  · exact hnLeft _ (insertionStripParameter_mono h₁) _
  by_cases h₂ : L ≤ p.1
  · exact hnRight _ (insertionStripParameter_mono h₂) _
  have hMid := hnMid p ⟨⟨⟨(lt_of_not_ge h₁).le,(lt_of_not_ge h₂).le⟩,hp⟩,hRad⟩
  have hPair : ((j p).re,(j p).im) = p := by
    apply Prod.ext <;> simp [j]
  change dist (x.val (chordParameter (j p).im))
    (stripMap (u n).map ((j p).re,(j p).im)) < η at hMid
  have hIm : (j p).im = p.2 := congrArg Prod.snd hPair
  rw [hPair,hIm,dist_comm] at hMid
  exact hMid

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePhysicalExteriorCloseToChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePhysicalExteriorCloseToChord
