module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialNonlinearStructure
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# Smooth recovery of the actual spatial tube displacement

A fixed left inverse of the vertical differential makes the local
inverse function argument square. Smoothness of the physical map
therefore returns smoothness of its unique continuous displacement.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

section Recovery

variable {P A E B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A continuous displacement in a smooth parameter-dependent fibre map is
smooth within the source set when its physical value is smooth and the
vertical derivative at the point has a continuous left inverse. -/
theorem contDiffWithinAt_of_parametricImage {H : A × E → B} (hH : ContDiff ℝ ∞ H)
    {a : P → A} {x : P → E} {y : P → B} {K : Set P} {p : P}
    (hp : p ∈ K) (ha : ContDiffWithinAt ℝ ∞ a K p) (hx : ContinuousWithinAt x K p)
    (hy : ContDiffWithinAt ℝ ∞ y K p) (heq : EqOn y (fun q ↦ H (a q, x q)) K)
    (R : B →L[ℝ] E) (hR : ∀ v, R (fderiv ℝ H (a p, x p) (0, v)) = v) :
    ContDiffWithinAt ℝ ∞ x K p := by
  let q := (a p, x p)
  let L : A →L[ℝ] E :=
    R.comp ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ A E))
  let F : A × E → A × E := fun z ↦ (z.1, R (H z))
  let e : (A × E) ≃L[ℝ] (A × E) :=
    { toLinearEquiv :=
        { toFun := fun z ↦ (z.1, L z.1 + z.2)
          invFun := fun z ↦ (z.1, z.2 - L z.1)
          left_inv := fun ⟨v, w⟩ ↦ by simp
          right_inv := fun ⟨v, w⟩ ↦ by simp
          map_add' := fun v w ↦ by ext <;> simp [add_assoc, add_left_comm, add_comm]
          map_smul' := fun c v ↦ by ext <;> simp [smul_add] }
      continuous_toFun := continuous_fst.prodMk ((L.continuous.comp continuous_fst).add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (L.continuous.comp continuous_fst)) }
  have he : e.toContinuousLinearMap =
      (ContinuousLinearMap.fst ℝ A E).prod (R.comp (fderiv ℝ H q)) := by
    apply ContinuousLinearMap.ext
    intro z
    rcases z with ⟨v, w⟩
    refine Prod.ext rfl ?_
    change L v + w = R (fderiv ℝ H q (v, w))
    have hsplit : (v, w) = ((v, (0 : E)) : A × E) + (0, w) := by simp
    rw [hsplit, map_add, map_add]
    exact congrArg (L v + ·) (hR w).symm
  have hF : ContDiffAt ℝ ∞ F q :=
    (contDiff_fst.prodMk (R.contDiff.comp hH)).contDiffAt
  have hD : DifferentiableAt ℝ H q := hH.differentiable (by simp) q
  have hd : HasFDerivAt F e.toContinuousLinearMap q := by
    rw [he]
    exact (ContinuousLinearMap.fst ℝ A E).hasFDerivAt.prodMk
      (R.hasFDerivAt.comp q hD.hasFDerivAt)
  let i := hF.toOpenPartialHomeomorph F hd (by simp)
  have hi : ContDiffAt ℝ ∞ i.symm (F q) := hF.to_localInverse hd (by simp)
  have hs : q ∈ i.source := hF.mem_toOpenPartialHomeomorph_source hd (by simp)
  let g : P → A × E := fun w ↦ (a w, R (y w))
  have hg : ContDiffWithinAt ℝ ∞ g K p :=
    ha.prodMk (R.contDiff.contDiffAt.comp_contDiffWithinAt p hy)
  have hg₀ : g p = F q := congrArg (fun z ↦ (a p, R z)) (heq hp)
  have hc := (hi.comp_contDiffWithinAt_of_eq p hg hg₀).snd
  apply hc.congr_of_eventuallyEq_of_mem _ hp
  have hnear : ∀ᶠ w in 𝓝[K] p, (a w, x w) ∈ i.source :=
    (ha.continuousWithinAt.prodMk hx).eventually (i.open_source.mem_nhds hs)
  filter_upwards [hnear, self_mem_nhdsWithin] with w hw hK
  have hg' : g w = i (a w, x w) := congrArg (fun z ↦ (a w, R z)) (heq hK)
  exact (congrArg Prod.snd (hg' ▸ i.left_inv hw : i.symm (g w) = (a w, x w))).symm

end Recovery

section Tube

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u)) {δ : ℝ}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Planes" => roundGraphSpatialPlanes G φ u T

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
  (roundGraphSpatialPlanes G φ u T))

/-- Smoothness of the true physical map returns smoothness of the same
weighted-completion representative, also at the closed-strip boundary. -/
theorem roundGraphSpatialTube_fullBoundedValue_contDiffWithinAt
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    {b : StripW1p δ Planes 4} (hb : b ∈ S.region) {w : Point} (hw : w ∈ closedStrip)
    (h : ContMDiffWithinAt 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) closedStrip w) :
    ContDiffWithinAt ℝ ∞ (S.fullBoundedValue b : Point → Fibre) closedStrip w := by
  let a := roundGraphSpatialFeatureMap G φ u T
  let x : Point → Fibre := S.fullBoundedValue b
  let y : Point → (D → Vec3) := sphereProductInclusion D ∘ stripMap (S.map b)
  let q := (a w, x w)
  have hy : ContDiffWithinAt ℝ ∞ y closedStrip w :=
    ((sphereProductInclusion_contMDiff D).contMDiffAt.comp_contMDiffWithinAt w h).contDiffWithinAt
  have heq : EqOn y (fun p ↦ roundGraphSpatialAmbient G φ u (a p, x p)) closedStrip := by
    intro p hp
    change sphereProductInclusion D (stripMap (S.map b) p) =
      roundGraphSpatialAmbient G φ u (roundGraphSpatialFeatureMap G φ u T p, x p)
    rw [roundGraphSpatialAmbient_eq_tube G φ u T S hTube p (x p)]
    apply congrArg (sphereProductInclusion D)
    change stripMap (S.map b) p = S.tube (p, S.fullBoundedValue b p)
    rw [S.stripMap_eq_tube hb hp, S.fullBoundedValue_apply]
    exact congrArg (fun z : ClosedStripDomain ↦ S.tube (p, S.value b z))
      (Subtype.ext (closedStripValuePoint_coe hp)).symm
  have hdom := roundGraphSpatialCoefficientDomain_mem_of_tube G φ u T S hTube w (x w)
    (S.value_ball hb (closedStripValuePoint w))
  exact contDiffWithinAt_of_parametricImage (contDiff_roundGraphSpatialAmbient G φ u) hw
    (contDiffOn_roundGraphSpatialFeatureMap G φ u T w hw) (S.fullBoundedValue b).continuous.continuousWithinAt
    hy heq (roundGraphSpatialRead G φ u q) (by
      intro v
      simpa only [fiberDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
        using roundGraphSpatialRead_apply G φ u q hdom v)

end Tube

end JainFirst.Floer.V4

