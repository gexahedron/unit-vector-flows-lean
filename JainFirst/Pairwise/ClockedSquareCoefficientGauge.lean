module

public import JainFirst.Pairwise.SignedSquareEndpointGauge
public import JainFirst.Floer.Cards.PolygonMapDisc
public import JainFirst.StripCompactnessRelativeCyclesCore
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.UnitInterval.Contractible

/-!
# Comparing weighted squares under a time-dependent change of coordinates

Lift each square to the time cylinder. The two induced labelled evaluations
there agree on closed classes because the coordinate change on each relative
disc is homotopic to its restriction to that boundary time. Hence the
difference on open squares is a single endpoint gauge. This does not assume
that the coefficients agree on nonclosed classes or choose a separate
normalization for each ordered pair.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped BigOperators

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "T" => ChordInterval
local notation "Q" => ChordInterval × ChordInterval
local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {ι κ κ' X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : ι → T) (L : κ → Set X) (ρ : ι → κ) (K : κ' → Set Y) (σ : ι → κ')
    (f : C(T × X, Y))
    (hf : ∀ j x, x ∈ L (ρ j) → f (τ j, x) ∈ K (σ j))

/-- Each source boundary is labelled by its time as well as its support. -/
def clockedLabels (j : ι) : Set (T × X) := {q | q.1 = τ j ∧ q.2 ∈ L (ρ j)}

/-- The projection from the time cylinder to the original coordinates. -/
def clockedProjection : TopCat.of (T × X) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- The transformation restricted to one boundary time. -/
def clockedSlice (j : ι) : TopCat.of X ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun x ↦ f (τ j, x), f.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem clockedProjection_mapsTo (j : ι) :
    MapsTo (clockedProjection (X := X)) (clockedLabels τ L ρ j) (L (ρ j)) :=
  fun _ h ↦ h.2

include hf in
theorem clockedSlice_mapsTo (j : ι) : MapsTo (clockedSlice τ f j) (L (ρ j)) (K (σ j)) :=
  hf j

include hf in
theorem clockedMap_mapsTo (j : ι) :
    MapsTo (TopCat.ofHom f) (clockedLabels τ L ρ j) (K (σ j)) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  change t = τ j at ht
  change f (t, x) ∈ K (σ j)
  exact ht.symm ▸ hf j x hx

/-- Time contraction toward a labelled boundary slice leaves that boundary
fixed. Thus the original time-dependent map and the frozen slice map have
the same pushforward on the singular homology of this pair. -/
theorem clockedMap_relativeHomology (j : ι) (n : ℕ) :
    TopPair.singularHomologyMap (PolygonClass.labelPairMap (X := TopCat.of (T × X)) (Y := TopCat.of Y) (clockedLabels τ L ρ) K
      (TopCat.ofHom f) σ (clockedMap_mapsTo τ L ρ K σ f hf) j) Zₘ n =
    TopPair.singularHomologyMap (PolygonClass.labelPairMap (X := TopCat.of (T × X)) (Y := TopCat.of X) (clockedLabels τ L ρ) L
      clockedProjection ρ (clockedProjection_mapsTo τ L ρ) j) Zₘ n ≫
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (B := L (ρ j)) (B' := K (σ j)) (clockedSlice τ f j)
      (clockedSlice_mapsTo τ L ρ K σ f hf j)) Zₘ n := by
  let pr := clockedProjection (X := X)
  let g := clockedSlice τ f j
  let H : (TopCat.ofHom f).hom.Homotopy (pr ≫ g).hom := {
    toFun p := f (Icc.convexComb p.2.1 (τ j) p.1, p.2.2)
    continuous_toFun := f.continuous.comp
      ((Icc.continuous_convexComb_prod.comp
        (continuous_snd.fst.prodMk (continuous_const.prodMk continuous_fst))
      ).prodMk continuous_snd.snd)
    map_zero_left p := by
      change f (Icc.convexComb p.1 (τ j) 0, p.2) = f p
      rw [Icc.convexComb_zero]
    map_one_left p := by
      change f (Icc.convexComb p.1 (τ j) 1, p.2) = f (τ j, p.2)
      rw [Icc.convexComb_one] }
  have hH (r : unitInterval) (p : T × X) (hp : p ∈ clockedLabels τ L ρ j) :
      H (r, p) ∈ K (σ j) := by
    change f (Icc.convexComb p.1 (τ j) r, p.2) ∈ K (σ j)
    rw [hp.1, Icc.convexComb_eq]
    exact hf j p.2 hp.2
  have he := (TopPair.ofSubsetHomotopy (B := clockedLabels τ L ρ j) (B' := K (σ j)) H hH).congr_singularHomologyMap Zₘ n
  exact he.trans (by
    rw [← TopPair.singularHomologyMap_comp]
    congr 1
    exact TopPair.ofSubsetMap_comp pr g (B := clockedLabels τ L ρ j) (B' := L (ρ j)) (B'' := K (σ j)) (clockedProjection_mapsTo τ L ρ j)
      (clockedSlice_mapsTo τ L ρ K σ f hf j) _)

variable {C : Type} [AddCommGroup C]

/-- Pull a labelled evaluation on the original coordinates back to the time cylinder. -/
def clockedOldEvaluation (old : PolygonClass (TopCat.of X) L →ₗ[ℤ] C) :
    PolygonClass (TopCat.of (T × X)) (clockedLabels τ L ρ) →ₗ[ℤ] C :=
  old.comp (PolygonClass.map (X := TopCat.of (T × X)) (Y := TopCat.of X) (clockedLabels τ L ρ) L clockedProjection ρ
    (clockedProjection_mapsTo τ L ρ)).hom

/-- Pull the evaluation in the transformed coordinates back to the same cylinder. -/
def clockedNewEvaluation (new : PolygonClass (TopCat.of Y) K →ₗ[ℤ] C) :
    PolygonClass (TopCat.of (T × X)) (clockedLabels τ L ρ) →ₗ[ℤ] C :=
  new.comp (PolygonClass.map (X := TopCat.of (T × X)) (Y := TopCat.of Y) (clockedLabels τ L ρ) K (TopCat.ofHom f) σ
    (clockedMap_mapsTo τ L ρ K σ f hf)).hom

/-- Equality of disc evaluations at each boundary time is sufficient for
agreement on every closed labelled class in the time cylinder. -/
theorem clockedEvaluation_eq_of_boundary_eq_zero [Fintype ι] [SimplyConnectedSpace X]
    (j₀ : ι) (x₀ : X)
    (old : PolygonClass (TopCat.of X) L →ₗ[ℤ] C)
    (new : PolygonClass (TopCat.of Y) K →ₗ[ℤ] C)
    (hdisc : ∀ (j : ι) (d : ↥((TopPair.ofSubset (X := TopCat.of X) (L (ρ j))).singularHomology Zₘ 2)),
      new (PolygonClass.disc (X := TopCat.of Y) K (σ j) (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := L (ρ j)) (B' := K (σ j)) (clockedSlice τ f j)
          (clockedSlice_mapsTo τ L ρ K σ f hf j)) Zₘ 2 d)) =
        old (PolygonClass.disc (X := TopCat.of X) L (ρ j) d))
    (c : PolygonClass (TopCat.of (T × X)) (clockedLabels τ L ρ))
    (hc : PolygonClass.boundary (X := TopCat.of (T × X)) (clockedLabels τ L ρ) c = 0) :
    clockedNewEvaluation τ L ρ K σ f hf new c = clockedOldEvaluation τ L ρ old c := by
  obtain ⟨d, rfl⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := TopCat.of (T × X)) (clockedLabels τ L ρ) (0, x₀) j₀ c hc
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold clockedNewEvaluation clockedOldEvaluation
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change new ((PolygonClass.disc (X := TopCat.of (T × X)) _ j ≫ PolygonClass.map (X := TopCat.of (T × X)) (Y := TopCat.of Y) _ K (TopCat.ofHom f) σ
      (clockedMap_mapsTo τ L ρ K σ f hf)) (d j)) =
    old ((PolygonClass.disc (X := TopCat.of (T × X)) _ j ≫ PolygonClass.map (X := TopCat.of (T × X)) (Y := TopCat.of X) _ L clockedProjection ρ
      (clockedProjection_mapsTo τ L ρ)) (d j))
  rw [PolygonClass.map_disc, PolygonClass.map_disc,
    clockedMap_relativeHomology τ L ρ K σ f hf, Category.assoc]
  exact hdisc j _

/-- Lift the actual compactified strip map to the time cylinder. -/
@[expose] def clockedSquare (u : C(Q, X)) : C(Q, T × X) :=
  ⟨fun q ↦ (q.2, u q), continuous_snd.prodMk u.continuous⟩

/-- Lift the full chord, not merely its two labelled endpoints. -/
@[expose] def clockedChord (p : C(T, X)) : C(T, T × X) :=
  ⟨fun t ↦ (t, p t), continuous_id.prodMk p.continuous⟩

theorem clockedSquare_side (u : C(Q, X)) (t : T) (j : ι) (ht : t = τ j)
    (hu : ∀ s, u (s, t) ∈ L (ρ j)) :
    ∀ s, clockedSquare u (s, t) ∈ clockedLabels τ L ρ j :=
  fun s ↦ ⟨ht, hu s⟩

include hf in
theorem clockedSquare_image_side (u : C(Q, X)) (t : T) (j : ι) (ht : t = τ j)
    (hu : ∀ s, u (s, t) ∈ L (ρ j)) :
    ∀ s, (f.comp (clockedSquare u)) (s, t) ∈ K (σ j) :=
  fun s ↦ clockedMap_mapsTo τ L ρ K σ f hf j (clockedSquare_side τ L ρ u t j ht hu s)

/-- One gauge compares all actual compactified squares and both their full
chord ends under the time-dependent transformation. -/
theorem exists_clockedSquare_endpoint_gauge [Fintype ι] [SimplyConnectedSpace X] {Γ : Type}
    (a b : ι) (ha : τ a = 0) (hb : τ b = 1) (x₀ : X)
    (old : PolygonClass (TopCat.of X) L →ₗ[ℤ] C)
    (new : PolygonClass (TopCat.of Y) K →ₗ[ℤ] C)
    (hdisc : ∀ (j : ι) (d : ↥((TopPair.ofSubset (X := TopCat.of X) (L (ρ j))).singularHomology Zₘ 2)),
      new (PolygonClass.disc (X := TopCat.of Y) K (σ j) (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := L (ρ j)) (B' := K (σ j)) (clockedSlice τ f j)
          (clockedSlice_mapsTo τ L ρ K σ f hf j)) Zₘ 2 d)) =
        old (PolygonClass.disc (X := TopCat.of X) L (ρ j) d))
    (chord : Γ → C(T, X)) (hL : ∀ x, chord x 0 ∈ L (ρ a))
    (hU : ∀ x, chord x 1 ∈ L (ρ b)) :
    ∃ gauge : Γ → C, ∀ (input output : Γ) (u : C(Q, X))
        (h₀ : ∀ s, u (s, 0) ∈ L (ρ a)) (h₁ : ∀ s, u (s, 1) ∈ L (ρ b)),
      signedSquareEnd u 1 = chord input → signedSquareEnd u 0 = chord output →
      new (signedSquareClass K (σ a) (σ b) (f.comp (clockedSquare u))
        (clockedSquare_image_side τ L ρ K σ f hf u 0 a ha.symm h₀)
        (clockedSquare_image_side τ L ρ K σ f hf u 1 b hb.symm h₁)) -
      old (signedSquareClass L (ρ a) (ρ b) u h₀ h₁) = gauge input - gauge output := by
  obtain ⟨gauge, hg⟩ := exists_signedSquare_endpoint_gauge (clockedLabels τ L ρ) a b
    (clockedOldEvaluation τ L ρ old) (clockedNewEvaluation τ L ρ K σ f hf new)
    (fun c hc ↦ clockedEvaluation_eq_of_boundary_eq_zero τ L ρ K σ f hf a x₀ old new hdisc c hc)
    (fun x ↦ clockedChord (chord x))
    (fun x ↦ ⟨ha.symm, hL x⟩) (fun x ↦ ⟨hb.symm, hU x⟩)
  refine ⟨gauge, fun x y u h₀ h₁ hx hy ↦ ?_⟩
  have he (s : T) : signedSquareEnd (clockedSquare u) s = clockedChord (signedSquareEnd u s) :=
    ContinuousMap.ext fun _ ↦ rfl
  have h := hg x y (clockedSquare u)
    (clockedSquare_side τ L ρ u 0 a ha.symm h₀) (clockedSquare_side τ L ρ u 1 b hb.symm h₁)
    ((he 1).trans (congrArg clockedChord hx)) ((he 0).trans (congrArg clockedChord hy))
  unfold clockedNewEvaluation clockedOldEvaluation at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  change new (PolygonClass.map (X := TopCat.of (T × X)) (Y := TopCat.of Y) (clockedLabels τ L ρ) K (TopCat.ofHom f) σ
      (clockedMap_mapsTo τ L ρ K σ f hf) (signedSquareClass (clockedLabels τ L ρ) a b
        (clockedSquare u) _ _)) -
    old (PolygonClass.map (X := TopCat.of (T × X)) (Y := TopCat.of X) (clockedLabels τ L ρ) L clockedProjection ρ
      (clockedProjection_mapsTo τ L ρ) (signedSquareClass (clockedLabels τ L ρ) a b
        (clockedSquare u) _ _)) = gauge x - gauge y at h
  rw [signedSquareClass_map, signedSquareClass_map] at h
  exact h

end JainFirst.Floer
