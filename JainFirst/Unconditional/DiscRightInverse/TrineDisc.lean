module

public import JainFirst.Unconditional.DiscRightInverse.EndpointChart
public import JainFirst.Unconditional.DiscRightInverse.Nodal
public import JainFirst.Pairwise.NativeHeightTrineEndpoint
public import JainFirst.Pairwise.NativeHeightTorusEndpoint
public import JainFirst.Native.NativeDiscFacePreglueTrineFibre
public import JainFirst.Unconditional.DiscResidual.Faces

/-!
# The disc side of every trine disc face (lane `disc_right_inverse`, part D5)

A disc face of the selected trine datum `F.data a` is a chord `x`, a side `upper` and an element `b`
of the Maslov-two evaluation fibre `TrineFaceFibre F a x upper` at the endpoint of `x` on that side
(lower: the trine, upper: the equators). The published endpoint contracts are the `Prop`s
`NativeHeightTrine.roundEndpointAcceptance` (lower) and `NativeHeightTorus.roundEndpointAcceptance`
(upper), in the brane `trineArcBrane upper`, for every exponent `q > 2`.

`TrineFaceChart F a b` keeps ONE choice of their witnesses at the exponent `4`: the representative
marked at `1` of the quotient point of `b`, and one `EndpointChartData` (all witnesses and clauses of
`DiscEndpointChart`). From it: the disc operator `operator` (surjective, Fredholm, index
`dim L = 3`), the disc evaluation `discEvaluation` (onto and injective on the kernel), the base point
`data.centre` over the chord end (unique: the brane embedding is `Subtype.val`), and the reading
property `TrineFaceChart.discEvaluation_reading`.

* `nonempty_trineFaceChart`: every trine face has such a chart (no hypothesis).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.NativeDiscFacePreglue JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {εL : ℝ} (F : TrineKleinHilbertHeightFamily εL) (a : HilbertParameters)

/-- ONE choice of the published endpoint witnesses of a trine face, exponent `4`. -/
structure TrineFaceChart {x : HamiltonianChord (F.data a) globalTrine globalEquators}
    {upper : Bool} (b : TrineFaceFibre F a x upper) where
  /-- The representative of the quotient point of `b`, marked at `1`. -/
  disc : MarkedDisc triangleProductStructure 1 b.1.val
  quotient : (Quotient.mk _ disc : DiscModuli triangleProductStructure 1 b.1.val) = b.2.val
  mark : disc.mark 0 = ⟨1, by simp [discBoundary]⟩
  /-- All witnesses of the published `DiscEndpointChart`. -/
  data : EndpointChartData (trineArcBrane upper) triangleProductStructure disc
    (sideChordPoint x upper) discExponent

variable {F a}

namespace TrineFaceChart

variable {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {b : TrineFaceFibre F a x upper} (c : TrineFaceChart F a b)

/-- The representative takes the chord end at the mark `1`. -/
theorem disc_value_mark : c.disc.map.val.toFun 1 = (sideChordPoint x upper).val := by
  have h : DiscModuli.eval 0 (Quotient.mk _ c.disc : DiscModuli triangleProductStructure 1
      b.1.val) = sideChordPoint x upper :=
    c.quotient ▸ b.2.property
  have hv := congrArg Subtype.val h
  change c.disc.map.val.toFun (c.disc.mark 0).val = (sideChordPoint x upper).val at hv
  simpa only [c.mark] using hv

/-- The base point lies over the end of the chord on the side. -/
theorem centre_embedding :
    (trineArcBrane upper).embedding c.data.centre = x.val (sideEndpoint upper) :=
  c.data.centre_embedding

/-- The base point is the unique point of the brane over the chord end. -/
theorem centre_unique {y : (trineArcBrane upper).carrier}
    (hy : (trineArcBrane upper).embedding y = x.val (sideEndpoint upper)) : y = c.data.centre :=
  Subtype.val_injective (hy.trans c.centre_embedding.symm)

/-- **The trine disc evaluation reads the tangent vector of the variation at the mark.** -/
theorem discEvaluation_reading (v : c.data.slice.ker)
    (ξ : ℂ → EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hv : (v.val.val : ℂ → _ × _ × _) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
      surfaceJet compactDiscNorm Floer.closedDisc ξ) :
    mfderiv (trineArcBrane upper).model I₃ (trineArcBrane upper).embedding c.data.centre
        (fderiv ℝ c.data.evaluation 0 v) = (c.data.frame 0 1).symm (ξ 1) := by
  have hM : IsManifold (trineArcBrane upper).model 1 (trineArcBrane upper).carrier := by
    have := trineArcBrane_isManifold upper
    exact IsManifold.of_le (n := ∞) (by norm_cast)
  exact c.data.discEvaluation_reading hM Subtype.val_injective c.disc_value_mark
    ((trineArcBrane_isSmoothEmbedding upper).contMDiff.mdifferentiableAt (by simp)) v ξ hξ hv

end TrineFaceChart

/-- The tangent map of the trine arc brane is injective. -/
theorem trineArcBrane_mfderiv_injective (upper : Bool) (y : (trineArcBrane upper).carrier) :
    Injective (mfderiv (trineArcBrane upper).model I₃ (trineArcBrane upper).embedding y) :=
  (trineArcBrane_isSmoothEmbedding upper).isImmersion.mfderiv_injective (by simp) y

variable (F a) in
/-- **(D5) Every trine disc face has a packaged chart.** -/
theorem nonempty_trineFaceChart (x : HamiltonianChord (F.data a) globalTrine globalEquators)
    (upper : Bool) (b : TrineFaceFibre F a x upper) : Nonempty (TrineFaceChart F a b) := by
  cases upper
  · have h := (discEndpointAcceptance_iff_charts _ _ _ _ _).1
      (NativeHeightTrine.roundEndpointAcceptance (q := 4) (by norm_num)
        ⟨x.val chordStart, x.property.1⟩)
    obtain ⟨u, hu, hm, hc⟩ := h.2.2 b
    obtain ⟨d⟩ := discEndpointChart_iff.1 hc
    exact ⟨⟨u, hu, hm, d⟩⟩
  · have h := (discEndpointAcceptance_iff_charts _ _ _ _ _).1
      (NativeHeightTorus.roundEndpointAcceptance (q := 4) (by norm_num)
        ⟨x.val chordFinish, x.property.2.1⟩)
    obtain ⟨u, hu, hm, hc⟩ := h.2.2 b
    obtain ⟨d⟩ := discEndpointChart_iff.1 hc
    exact ⟨⟨u, hu, hm, d⟩⟩

end JainFirst.Unconditional.DiscRightInverse
