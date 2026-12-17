module
public import JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame
public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalVerticalFrameCore
import all JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation
import all JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedAmbientFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame

/-! The actual moving raw product frame keeps the verified rates of its
literal certified sphere transports. Its planar frame is the actual
constant identity even when its planar centre is not stationary. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti WithLp
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "Width" => Icc (0 : ℝ) 1
local notation "raw" => (fun p : UnitSphere ↦ ofLp (p : Vec3))

/-- The chosen certified product matrix, not a relaxed or reselected
frame, approaches its exact full-width constant face at the original rate. -/
theorem retainedMovingRawFrame_tailMatrix_of_certifiedFactors
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (u : C(Square,Target)) (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (x : Target) (hFace : ∀ t, u (face d,t) = x)
    {r : ℝ} (hr : 0 < r) :
    let v := planarGaugePullbackCenter W forward u
    let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    let ρ := fun s : ℝ ↦ Real.exp (-r * |s|)
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    SphereStripCertifiedTails v₀ T₀.matrix →
    SphereStripCertifiedTails v₁ T₁.matrix →
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ q, F.matrix q = (mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ vD T₀ T₁ Td).matrix q) →
    (∀ (f : Target → (Fin 3 → ℝ)), ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ f →
      ∃ C > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
        DifferentiableWithinAt ℝ (f ∘ stripMap u) closedStrip (s,t) ∧
        ‖f (stripMap u (s,t)) - f x‖ +
          ‖fderivWithin ℝ (f ∘ stripMap u) closedStrip (s,t)‖ ≤ C*ρ s) →
    CobordismFixedBoundaryMatrixProfile F.matrix d ρ := by
  dsimp only
  intro T₀ T₁ Td hT₀ hT₁ hTd hMat hJets
  let v := planarGaugePullbackCenter W forward u
  let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
  let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
  let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
  let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
  let ρ := fun s : ℝ ↦ Real.exp (-r * |s|)
  let j₀ : Target → (Fin 3 → ℝ) := fun p ↦ raw p.1.2.1
  let j₁ : Target → (Fin 3 → ℝ) := fun p ↦ raw p.1.2.2
  let jD (j : D) : Target → (Fin 3 → ℝ) := fun p ↦ raw (p.2 j)
  have hj₀ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ j₀ := contMDiff_unitSphere_raw.comp
    (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst))
  have hj₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ j₁ := contMDiff_unitSphere_raw.comp
    (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_fst))
  have hjD (j : D) : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (jD j) := contMDiff_unitSphere_raw.comp
    ((contMDiff_apply (i := j)).comp contMDiff_snd)
  have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d
  have hn : ∀ᶠ s in tail d, 0 ≤ ρ s := Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  have he₀ (t : ChordInterval) : v₀ (face d,t) = x.1.2.1 := by
    change (u (face d,t)).1.2.1 = x.1.2.1
    exact congrArg (fun p : Target ↦ p.1.2.1) (hFace t)
  have he₁ (t : ChordInterval) : v₁ (face d,t) = x.1.2.2 := by
    change (u (face d,t)).1.2.2 = x.1.2.2
    exact congrArg (fun p : Target ↦ p.1.2.2) (hFace t)
  have heD (t : ChordInterval) : vD (face d,t) = x.2 := by
    change (u (face d,t)).2 = x.2
    exact congrArg Prod.snd (hFace t)
  obtain ⟨B₀,hB₀,hRaw₀⟩ := hJets j₀ hj₀
  obtain ⟨B₁,hB₁,hRaw₁⟩ := hJets j₁ hj₁
  have hR₀ : ∀ᶠ s in tail d, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (raw ∘ stripMap v₀) closedStrip (s,t) ∧
      ‖raw (stripMap v₀ (s,t)) - raw x.1.2.1‖ +
      ‖fderivWithin ℝ (raw ∘ stripMap v₀) closedStrip (s,t)‖ ≤ B₀*ρ s := hRaw₀
  have hR₁ : ∀ᶠ s in tail d, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (raw ∘ stripMap v₁) closedStrip (s,t) ∧
      ‖raw (stripMap v₁ (s,t)) - raw x.1.2.2‖ +
      ‖fderivWithin ℝ (raw ∘ stripMap v₁) closedStrip (s,t)‖ ≤ B₁*ρ s := hRaw₁
  have hRD (j : D) : ∃ B > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ raw (stripMap vD z j)) closedStrip (s,t) ∧
      ‖raw (stripMap vD (s,t) j) - raw (x.2 j)‖ +
      ‖fderivWithin ℝ (fun z ↦ raw (stripMap vD z j)) closedStrip (s,t)‖ ≤ B*ρ s :=
    hJets (jD j) (hjD j)
  obtain ⟨P₀,hP₀,hEnd₀,hProf₀⟩ := hT₀.exists_end_C1 d he₀ hρ hB₀ hR₀
  obtain ⟨P₁,hP₁,hEnd₁,hProf₁⟩ := hT₁.exists_end_C1 d he₁ hρ hB₁ hR₁
  have hF₀ : CobordismFixedBoundaryMatrixProfile T₀.matrix d ρ := by
    change CobordismFixedBoundaryMatrixProfile T₀.matrix d (fun s ↦ Real.exp (-r * |s|))
    exact ⟨hEnd₀,P₀,hP₀,hProf₀⟩
  have hF₁ : CobordismFixedBoundaryMatrixProfile T₁.matrix d ρ := by
    change CobordismFixedBoundaryMatrixProfile T₁.matrix d (fun s ↦ Real.exp (-r * |s|))
    exact ⟨hEnd₁,P₁,hP₁,hProf₁⟩
  let A₀ := mixedStageCobordismRelativeCertifiedSphereFrame v₀ T₀
  let A₁ := mixedStageCobordismRelativeCertifiedSphereFrame v₁ T₁
  let AD := mixedStageCobordismRelativeCertifiedSphereProductFrame vD Td
  have hA₀ : CobordismFixedBoundaryMatrixProfile A₀.matrix d ρ :=
    hF₀.comp T₀.smooth _ (contDiff_fixedBoundary_readRotation _) hρ
  have hA₁ : CobordismFixedBoundaryMatrixProfile A₁.matrix d ρ :=
    hF₁.comp T₁.smooth _ (contDiff_fixedBoundary_readRotation _) hρ
  have hAD : CobordismFixedBoundaryMatrixProfile AD.matrix d ρ := by
    have h : CobordismFixedBoundaryMatrixProfile Td.matrixMap d ρ :=
      Td.exists_certified_end_C1 hTd d heD hρ hn hRD
    exact h.comp Td.matrixMap_smooth _ (contDiff_fixedBoundary_readProductRotation _) hρ
  let P := cobordismFixedBoundary_complexFrame c
  have hP : CobordismFixedBoundaryMatrixProfile P.matrix d ρ :=
    CobordismFixedBoundaryMatrixProfile.const _ d hn
  let G := mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ vD T₀ T₁ Td
  have hG : CobordismFixedBoundaryMatrixProfile G.matrix d ρ :=
    fixedBoundary_ambientProdProfile _ _ hr
      (fixedBoundary_ambientProdProfile _ _ hr hP
        (fixedBoundary_ambientProdProfile A₀ A₁ hr hA₀ hA₁)) hAD
  have he : F.matrix = G.matrix := ContinuousMap.ext hMat
  exact he.symm ▸ hG

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingRawFrame_tailMatrix_of_certifiedFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingRawFrame_tailMatrix_of_certifiedFactors

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
