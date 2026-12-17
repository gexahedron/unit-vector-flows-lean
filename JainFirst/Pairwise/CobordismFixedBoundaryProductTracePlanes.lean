module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import JainFirst.Native.StripAnalysis.StripBinaryProductCarrier

/-! The two trace planes on the actual native product chart are the
products of the two original physical trace planes. In particular,
the choice of an inverse image in the range of an embedding does
not introduce a different boundary point. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Native.StripAnalysis

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Square" => ChordInterval × ChordInterval

variable {E F B D H K H' K' M N X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace H'] [TopologicalSpace K']
  [MetricSpace M] [MetricSpace N] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace H' X] [ChartedSpace K' Y]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {I' : ModelWithCorners ℝ B H'} {J' : ModelWithCorners ℝ D K'}
  [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold I' ∞ X] [IsManifold J' ∞ Y]

/-- Pulling a product boundary tangent space back by the literal product
of the center frames gives exactly the product of the original pullbacks. -/
theorem cobordismFixedBoundary_productTracePlane_at
    (f : SmoothEmbedding I' I ∞ X M) (g : SmoothEmbedding J' J ∞ Y N)
    (x : X) (y : Y) {m : M} {n : N}
    (e : E ≃L[ℝ] TangentSpace I m) (e' : F ≃L[ℝ] TangentSpace J n) :
    (mfderiv (I'.prod J') (I.prod J) (f.prodMap g) (x,y)).range.comap
      (e.prodCongr e').toContinuousLinearMap.toLinearMap =
    ((mfderiv I' I f x).range.comap e.toContinuousLinearMap.toLinearMap).prod
      ((mfderiv J' J g y).range.comap e'.toContinuousLinearMap.toLinearMap) := by
  rw [SmoothEmbedding.coe_prodMap]
  change ((mfderiv (I'.prod J') (I.prod J) (Prod.map f g) (x,y)).toLinearMap.range).comap _ = _
  rw [mfderiv_prodMap (f.contMDiff.mdifferentiableAt (by simp))
    (g.contMDiff.mdifferentiableAt (by simp))]
  change (((mfderiv I' I f x).toLinearMap.prodMap
    (mfderiv J' J g y).toLinearMap).range).comap
      (e.toContinuousLinearMap.toLinearMap.prodMap e'.toContinuousLinearMap.toLinearMap) = _
  rw [LinearMap.range_prodMap, LinearMap.prodMap_comap_prod]

/-- The selected preimage of a product range witness is the product of
the original preimages. This uses injectivity, not definitional equality
of independent choice terms. -/
theorem cobordismFixedBoundary_productRange_choose
    (f : SmoothEmbedding I' I ∞ X M) (g : SmoothEmbedding J' J ∞ Y N)
    {m : M} {n : N} (hm : m ∈ range f) (hn : n ∈ range g)
    (h : (m,n) ∈ range (f.prodMap g)) :
    h.choose = (hm.choose,hn.choose) := by
  apply (f.prodMap g).isSmoothEmbedding.isEmbedding.injective
  refine h.choose_spec.trans ?_
  rw [SmoothEmbedding.prodMap_apply]
  exact (Prod.ext hm.choose_spec hn.choose_spec).symm

/-- The two trace planes used by the maintained weighted tube: pointwise
product, including all longitudinal parameters, in the unmodified
boundary witness and the unmodified center frames of both factors. -/
theorem cobordismFixedBoundary_productTracePlanes
    (f₀ f₁ : SmoothEmbedding I' I ∞ X M)
    (g₀ g₁ : SmoothEmbedding J' J ∞ Y N)
    (u : C(Square, M)) (v : C(Square, N))
    (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q))
    (e' : ∀ q, F ≃L[ℝ] TangentSpace J (v q))
    (hu₀ : ∀ s, u (s,chordStart) ∈ range f₀)
    (hu₁ : ∀ s, u (s,chordFinish) ∈ range f₁)
    (hv₀ : ∀ s, v (s,chordStart) ∈ range g₀)
    (hv₁ : ∀ s, v (s,chordFinish) ∈ range g₁)
    (h₀ : ∀ s, u.prodMk v (s,chordStart) ∈ range (f₀.prodMap g₀))
    (h₁ : ∀ s, u.prodMk v (s,chordFinish) ∈ range (f₁.prodMap g₁)) :
    cobordismFixedBoundaryTracePlanes (f₀.prodMap g₀) (f₁.prodMap g₁) (u.prodMk v)
      (fun q ↦ (e q).prodCongr (e' q)) h₀ h₁ =
      stripBinaryPlanes
        (cobordismFixedBoundaryTracePlanes f₀ f₁ u e hu₀ hu₁)
        (cobordismFixedBoundaryTracePlanes g₀ g₁ v e' hv₀ hv₁) := by
  funext side s
  cases side
  · simp only [cobordismFixedBoundaryTracePlanes, stripBinaryPlanes, Bool.false_eq_true, ite_false]
    rw [cobordismFixedBoundary_productRange_choose f₀ g₀ (hu₀ (stripParameter s)) (hv₀ (stripParameter s))
      (h₀ (stripParameter s))]
    exact cobordismFixedBoundary_productTracePlane_at f₀ g₀ _ _ _ _
  · simp only [cobordismFixedBoundaryTracePlanes, stripBinaryPlanes, ite_true]
    rw [cobordismFixedBoundary_productRange_choose f₁ g₁ (hu₁ (stripParameter s)) (hv₁ (stripParameter s))
      (h₁ (stripParameter s))]
    exact cobordismFixedBoundary_productTracePlane_at f₁ g₁ _ _ _ _

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold I' ∞ X] in
/-- Reassociating the native target by an actual smooth equivalence and
transporting the center frame by its derivative leaves the trace plane
in the source coordinates unchanged. The ambient models may differ. -/
theorem cobordismFixedBoundary_tracePlane_diffeomorph
    (a : M ≃ₘ⟮I,J⟯ N) (f : X → M) (x : X)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃L[ℝ] TangentSpace I (f x)) :
    (mfderiv I' J (a ∘ f) x).range.comap
      (e.trans (a.mfderivToContinuousLinearEquiv (by simp) (f x))).toContinuousLinearMap.toLinearMap =
      (mfderiv I' I f x).range.comap e.toContinuousLinearMap.toLinearMap := by
  let d := a.mfderivToContinuousLinearEquiv (by simp) (f x)
  rw [show (mfderiv I' J (a ∘ f) x).range =
    (mfderiv I' I f x).range.map d.toLinearEquiv.toLinearMap from
    a.range_mfderiv_diffeomorph_comp (by simp) f x]
  ext v
  change d (e v) ∈ (mfderiv I' I f x).range.map d.toLinearEquiv.toLinearMap ↔
    e v ∈ (mfderiv I' I f x).range
  constructor
  · intro hv
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hv
    exact (d.injective he) ▸ hw
  · intro hv
    exact Submodule.mem_map.mpr ⟨e v, hv, rfl⟩


end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_productTracePlane_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_productTracePlane_at

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_productRange_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_productRange_choose

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_productTracePlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_productTracePlanes

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_tracePlane_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_tracePlane_diffeomorph
