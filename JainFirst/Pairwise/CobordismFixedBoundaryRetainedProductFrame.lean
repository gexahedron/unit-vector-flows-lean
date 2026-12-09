module

public import JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame
import all JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryCertifiedAmbientFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedAmbientFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame
import all JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation
import all JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation

/-! The certified round frame can be selected with its actual compact
frame retained as data. This strengthens the original existence
contract without changing its proof or downstream choices. -/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology WithLp
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "mid" => stripTransportMidpoint
local notation "S" => closedStrip
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "R³" => Fin 3 → ℝ
local notation "raw" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

variable (D : Type) [Fintype D]
local notation "Rest" => (D → UnitSphere)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iᶜ" => 𝓘(ℝ, ℂ)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod Iᶜ Iₚ)
local notation "Iᵣ" => (sphereProductModel D)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ Iᵣ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "nativeForm" => (nativeLiftedCollarForm.prod (sphereProductForm D))

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Compact" => (Pair × Rest)
local notation "IK" => (ModelWithCorners.prod Iₚ Iᵣ)
local notation "RV" => ((R² × R²) × (D → R²))

/-- The compact factor of the original edge-first ambient inclusion. -/
def cobordismFixedBoundary_compactProductInclusion :
    SmoothEmbedding IK 𝓘(ℝ, (Vec3 × Vec3) × (D → Vec3)) ∞ Compact
      ((Vec3 × Vec3) × (D → Vec3)) :=
  cobordismFixedBoundary_prodAmbient
    (cobordismFixedBoundary_prodAmbient cobordismFixedBoundary_sphereInclusion
      cobordismFixedBoundary_sphereInclusion)
    (cobordismFixedBoundary_sphereProductInclusion D)

/-- The literal compact projection of the compactified strip. -/
def cobordismFixedBoundary_compactCentre (u : C(Square, Target)) : C(Square, Compact) :=
  ⟨fun q ↦ ((u q).1.2,(u q).2), u.continuous.fst.snd.prodMk u.continuous.snd⟩

/-- The frame decomposition includes the actual smooth compact ambient
frame, with no arbitrary identification of the compact tangent. -/
def CobordismFixedBoundaryProductFrameCertificate {u : C(Square, Target)}
    (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u) : Prop :=
  ∃ K : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_compactProductInclusion D)
        (cobordismFixedBoundary_compactCentre D u),
    (∀ q : Square, ∀ x : Rₘ,
      let w := K.frame q (show RV from (x.1.2,x.2))
      F.frame q x = ((x.1.1,w.1),w.2)) ∧
    ∀ q : Square, ∀ x : Rₘ,
      let w := K.matrix q (show RV from (x.1.2,x.2))
      F.matrix q x = ((x.1.1,w.1),w.2)

/-- The original round-certificate construction retains a compact
physical frame as part of the very same selected frame. -/
theorem exists_mixedStageCobordismRelativeCertifiedRoundProductFrame (u : C(Square, Target))
    (hu : ContMDiffOn 𝓘(ℝ, Point) Iₘ ∞ (stripMap u) S)
    (a : Bool → Target) (ha : ∀ positive t, u (side positive, t) = a positive)
    {r : ℝ} (hr : 0 < r)
    (hJets : ∀ positive : Bool, CobordismFixedBoundaryEndReadoutJets Iₘ (stripMap u)
      (a positive) (!positive) r) :
    ∃ (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
      (e : Rₘ ≃L[ℝ] Fₘ),
      (∀ positive : Bool, CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|))) ∧
      mixedStageCobordismRelativeRoundReadout D F e ∧
      (∀ (q : Square) (x y : Rₘ), (nativeForm).eval₂ (u q) (F.frame q x) (F.frame q y) =
        (nativeForm).eval₂ (u (mid, mid)) x y) ∧
      CobordismFixedBoundaryProductFrameCertificate D F := by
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
        ‖raw (stripMap u₀ (s, t)) - raw (a positive).1.2.1‖ + ‖fderivWithin ℝ (raw ∘ stripMap u₀) S (s, t)‖ ≤
          C * Real.exp (-r * |s|) := by
    have H := (hJets positive).firstJet i₀ hi₀ hu
    cases positive <;> exact H
  have hRaw₁ (positive : Bool) : ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (raw ∘ stripMap u₁) S (s, t) ∧
        ‖raw (stripMap u₁ (s, t)) - raw (a positive).1.2.2‖ + ‖fderivWithin ℝ (raw ∘ stripMap u₁) S (s, t)‖ ≤
          C * Real.exp (-r * |s|) := by
    have H := (hJets positive).firstJet i₁ hi₁ hu
    cases positive <;> exact H
  have hRaw (positive : Bool) (d : D) : ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ raw (stripMap v z d)) S (s, t) ∧
        ‖raw (stripMap v (s, t) d) - raw ((a positive).2 d)‖ +
        ‖fderivWithin ℝ (fun z ↦ raw (stripMap v z d)) S (s, t)‖ ≤ C * Real.exp (-r * |s|) := by
    have H := (hJets positive).firstJet (j d) (hj d) hu
    cases positive <;> exact H
  obtain ⟨T₀, hT₀⟩ := exists_sphereStripTransport_certified u₀ h₀
  obtain ⟨T₁, hT₁⟩ := exists_sphereStripTransport_certified u₁ h₁
  obtain ⟨T, hT⟩ := exists_stripProductTransport_certified v hv
  have hF₀ := fixedBoundary_relativeSphereMatrixProfile u₀ T₀ hT₀
    (fun b ↦ (a b).1.2.1) (fun b t ↦ congrArg (fun x : Target ↦ x.1.2.1) (ha b t)) hr hRaw₀
  have hF₁ := fixedBoundary_relativeSphereMatrixProfile u₁ T₁ hT₁
    (fun b ↦ (a b).1.2.2) (fun b t ↦ congrArg (fun x : Target ↦ x.1.2.2) (ha b t)) hr hRaw₁
  let F₀ := fixedBoundary_certFrameSphere u₀ T₀
  let F₁ := fixedBoundary_certFrameSphere u₁ T₁
  let G := fixedBoundary_certFrameSphereProduct v T
  have hG (positive : Bool) :
      CobordismFixedBoundaryMatrixProfile G.matrix positive (fun s ↦ Real.exp (-r * |s|)) := by
    have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
    have hn : ∀ᶠ s in tail positive, 0 ≤ Real.exp (-r * |s|) := Eventually.of_forall (fun _ ↦ Real.exp_nonneg _)
    have h : CobordismFixedBoundaryMatrixProfile T.matrixMap positive (fun s ↦ Real.exp (-r * |s|)) :=
      T.exists_certified_end_C1 hT positive (fun t ↦ congrArg Prod.snd (ha positive t)) hρ hn (hRaw positive)
    exact h.comp T.matrixMap_smooth _ (contDiff_fixedBoundary_readProductRotation _) hρ
  let Fc := cobordismFixedBoundary_complexFrame c
  have hFc (positive : Bool) :
      CobordismFixedBoundaryMatrixProfile Fc.matrix positive (fun s ↦ Real.exp (-r * |s|)) :=
    CobordismFixedBoundaryMatrixProfile.const _ positive (Eventually.of_forall (fun _ ↦ Real.exp_nonneg _))
  let F := mixedStageCobordismRelativeProductRotationFrame D c u₀ u₁ v T₀ T₁ T
  have he : (c.prodMk (u₀.prodMk u₁)).prodMk v = u := ContinuousMap.ext fun _ ↦ rfl
  rw [← he]
  refine ⟨F, mixedStageCobordismRelativeFixedModel D u₀ u₁ v,
    fun positive ↦ fixedBoundary_ambientProdProfile _ _ hr
      (fixedBoundary_ambientProdProfile _ _ hr (hFc positive)
        (fixedBoundary_ambientProdProfile F₀ F₁ hr (hF₀ positive) (hF₁ positive))) (hG positive),
    mixedStageCobordismRelativeProductRotationFrame_roundReadout D c u₀ u₁ v T₀ T₁ T,
    mixedStageCobordismRelativeProductRotationFrame_area D c u₀ u₁ v T₀ T₁ T, ?_⟩
  let K := ((mixedStageCobordismRelativeCertifiedSphereFrame u₀ T₀).prodMap
    (mixedStageCobordismRelativeCertifiedSphereFrame u₁ T₁)).prodMap
      (mixedStageCobordismRelativeCertifiedSphereProductFrame v T)
  refine ⟨K, ?_, ?_⟩ <;> intro q x <;> rfl

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_compactProductInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_compactProductInclusion

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_compactCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_compactCentre

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundaryProductFrameCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundaryProductFrameCertificate

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeCertifiedRoundProductFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeCertifiedRoundProductFrame
