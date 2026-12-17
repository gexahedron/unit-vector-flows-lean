module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame

/-!
# One quantitative ambient frame on the literal selected strip

The native planar direction is fixed. Each genuine sphere factor has its
own certified rotation, all with the common actual ambient rate. The
result is the frame of the actual planar-times-round target itself.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology WithLp
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => closedStrip
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "R³" => (Fin 3 → ℝ)
local notation "raw" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

section Product

variable {E E' W W' H H' M M' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace H M] [ChartedSpace H' M']
  [IsManifold I ∞ M] [IsManifold J ∞ M']

private theorem fixedBoundary_ambientProdProfile
    {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
    {j : SmoothEmbedding J 𝓘(ℝ, W') ∞ M' W'}
    {u : C(Square, M)} {v : C(Square, M')}
    (F : CobordismFixedBoundaryAmbientFrame i u) (G : CobordismFixedBoundaryAmbientFrame j v)
    {positive : Bool} {r : ℝ} (hr : 0 < r)
    (hF : CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|)))
    (hG : CobordismFixedBoundaryMatrixProfile G.matrix positive (fun s ↦ Real.exp (-r * |s|))) :
    CobordismFixedBoundaryMatrixProfile (F.prodMap G).matrix positive (fun s ↦ Real.exp (-r * |s|)) := by
  obtain ⟨m, hm, h⟩ := hF.prodMap hG F.matrix_smooth G.matrix_smooth
    (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive)
  have he : m = (F.prodMap G).matrix := by
    apply ContinuousMap.ext
    intro q
    exact hm q
  exact he ▸ h

end Product

variable (D : Type) [Fintype D]

local notation "Rest" => (D → UnitSphere)
local notation "Target" => CobordismFixedBoundaryAmbient Rest
local notation "Iᶜ" => 𝓘(ℝ, ℂ)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod Iᶜ Iₚ)
local notation "Iᵣ" => (sphereProductModel D)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ Iᵣ)

/-- The literal native compactified strip determines one actual frame,
smooth on the physical strip and exponentially matched to constant
end frames in ambient operator norm. -/
theorem exists_cobordismFixedBoundary_certifiedAmbientFrame (u : C(Square, Target))
    (hu : ContMDiffOn 𝓘(ℝ, Point) Iₘ ∞ (stripMap u) S)
    (a : Bool → Target) (ha : ∀ positive t, u (side positive, t) = a positive)
    {r : ℝ} (hr : 0 < r)
    (hJets : ∀ positive : Bool, CobordismFixedBoundaryEndReadoutJets Iₘ (stripMap u)
      (a positive) (!positive) r) :
    ∃ F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u,
      ∀ positive : Bool, CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|)) := by
  let c : C(Square, ℂ) := ⟨fun q ↦ (u q).1.1, u.continuous.fst.fst⟩
  let u₀ : C(Square, UnitSphere) := ⟨fun q ↦ (u q).1.2.1, u.continuous.fst.snd.fst⟩
  let u₁ : C(Square, UnitSphere) := ⟨fun q ↦ (u q).1.2.2, u.continuous.fst.snd.snd⟩
  let v : C(Square, Rest) := ⟨fun q ↦ (u q).2, u.continuous.snd⟩
  have h₀ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u₀) S :=
    fun z hz ↦ (hu z hz).fst.snd.fst
  have h₁ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u₁) S :=
    fun z hz ↦ (hu z hz).fst.snd.snd
  have hv : ContMDiffOn 𝓘(ℝ, Point) Iᵣ ∞ (stripMap v) S :=
    fun z hz ↦ (hu z hz).snd
  let i₀ : Target → R³ := fun x ↦ raw x.1.2.1
  let i₁ : Target → R³ := fun x ↦ raw x.1.2.2
  let j (d : D) : Target → R³ := fun x ↦ raw (x.2 d)
  have hi₀ : ContMDiff Iₘ 𝓘(ℝ, R³) ∞ i₀ := contMDiff_unitSphere_raw.comp
    (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst))
  have hi₁ : ContMDiff Iₘ 𝓘(ℝ, R³) ∞ i₁ := contMDiff_unitSphere_raw.comp
    (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_fst))
  have hj (d : D) : ContMDiff Iₘ 𝓘(ℝ, R³) ∞ (j d) := contMDiff_unitSphere_raw.comp
    ((contMDiff_apply (i := d)).comp contMDiff_snd)
  have hRaw₀ (positive : Bool) : ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (raw ∘ stripMap u₀) S (s, t) ∧
        ‖raw (stripMap u₀ (s, t)) - raw (a positive).1.2.1‖ +
        ‖fderivWithin ℝ (raw ∘ stripMap u₀) S (s, t)‖ ≤ C * Real.exp (-r * |s|) := by
    have H := (hJets positive).firstJet i₀ hi₀ hu
    cases positive <;> exact H
  have hRaw₁ (positive : Bool) : ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (raw ∘ stripMap u₁) S (s, t) ∧
        ‖raw (stripMap u₁ (s, t)) - raw (a positive).1.2.2‖ +
        ‖fderivWithin ℝ (raw ∘ stripMap u₁) S (s, t)‖ ≤ C * Real.exp (-r * |s|) := by
    have H := (hJets positive).firstJet i₁ hi₁ hu
    cases positive <;> exact H
  have hRaw (positive : Bool) (d : D) : ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ raw (stripMap v z d)) S (s, t) ∧
        ‖raw (stripMap v (s, t) d) - raw ((a positive).2 d)‖ +
        ‖fderivWithin ℝ (fun z ↦ raw (stripMap v z d)) S (s, t)‖ ≤ C * Real.exp (-r * |s|) := by
    have H := (hJets positive).firstJet (j d) (hj d) hu
    cases positive <;> exact H
  obtain ⟨F₀, hF₀⟩ := exists_cobordismFixedBoundary_certifiedSphereFrame u₀ h₀
    (fun b ↦ (a b).1.2.1) (fun b t ↦ congrArg (fun x : Target ↦ x.1.2.1) (ha b t)) hr hRaw₀
  obtain ⟨F₁, hF₁⟩ := exists_cobordismFixedBoundary_certifiedSphereFrame u₁ h₁
    (fun b ↦ (a b).1.2.2) (fun b t ↦ congrArg (fun x : Target ↦ x.1.2.2) (ha b t)) hr hRaw₁
  obtain ⟨G, hG⟩ := exists_cobordismFixedBoundary_certifiedSphereProductFrame v hv
    (fun b ↦ (a b).2) (fun b t ↦ congrArg Prod.snd (ha b t)) hr hRaw
  let Fc := cobordismFixedBoundary_complexFrame c
  have hFc (positive : Bool) :
      CobordismFixedBoundaryMatrixProfile Fc.matrix positive (fun s ↦ Real.exp (-r * |s|)) := by
    exact CobordismFixedBoundaryMatrixProfile.const _ positive (Eventually.of_forall (fun _ ↦ Real.exp_nonneg _))
  let F := (Fc.prodMap (F₀.prodMap F₁)).prodMap G
  have he : (c.prodMk (u₀.prodMk u₁)).prodMk v = u := ContinuousMap.ext fun _ ↦ rfl
  rw [← he]
  exact ⟨F, fun positive ↦ fixedBoundary_ambientProdProfile _ _ hr
    (fixedBoundary_ambientProdProfile _ _ hr (hFc positive)
      (fixedBoundary_ambientProdProfile _ _ hr (hF₀ positive) (hF₁ positive))) (hG positive)⟩

end JainFirst.Pairwise
