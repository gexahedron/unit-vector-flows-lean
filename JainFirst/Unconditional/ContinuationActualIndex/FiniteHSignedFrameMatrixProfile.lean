module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHAbsoluteTubeGauge
public import JainFirst.Unconditional.ContinuationActualIndex.StationaryPhysicalFirstJet
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedAmbientFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
import all JainFirst.Floer.StripDomain

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti WithLp
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 NativeInterface.V2 ContinuationRemovable ContinuationEndJets
  JainFirst.Pairwise Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "endFace" d:max => ite (d = true) chordFinish chordStart
local notation "endFilter" d:max => ite (d = true) (atTop : Filter ℝ) atBot

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "raw" => (fun p : UnitSphere ↦ ofLp (p : Vec3))

/-- Keep the particular frame already selected by the certified finite-H
inverse-center construction. Its actual signed matrix profile is measured
at the genuine full chord of this original end, not at a replacement chart
or at a rate supplied by a matrix-tail hypothesis. -/
theorem finiteH_sameCertifiedFrame_signedMatrixProfile
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward d : Bool) (T : ℝ) (τ : C(Square,ℝ))
    (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ lower upper input output)
    (v : C(Square,Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Floer.closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame incl v)
    {r : ℝ} (hr : 0 < r)
    (hJets : ContinuationEndJetsAt u (!d) (if d then input else output) r)
    (hChord : ∀ t : ChordInterval,
      (if d then input else output) t = (if d then input else output) chordStart) :
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    SphereStripCertifiedTails v₀ T₀.matrix →
    SphereStripCertifiedTails v₁ T₁.matrix →
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ q, F.matrix q = ((ContinuousLinearMap.id ℝ ℂ).prodMap
      (((continuationRetainedCertFrameSphere v₀ T₀).matrix q).prodMap
        ((continuationRetainedCertFrameSphere v₁ T₁).matrix q))).prodMap
      ((continuationRetainedCertFrameSphereProduct vD Td).matrix q)) →
    CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|)) := by
  intro v₀ v₁ vD T₀ T₁ Td hT₀ hT₁ hTd hMat
  let p : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
  let g : C(ChordInterval,Target) := if d then input else output
  let x := g chordStart
  let ρ := fun s : ℝ ↦ Real.exp (-r * |s|)
  have hFace (t : ChordInterval) : u.map (endFace d,t) = x := by
    have ht : u.map (endFace d,t) = g t := by
      cases d
      · exact u.atOutput t
      · exact u.atInput t
    exact ht.trans (hChord t)
  have hPush := finiteHAbsoluteTubeGauge_recovers_center W forward T τ hτ u.map v hvRead
  have hSphere (q : Square) :
      ((v q).1.2, (v q).2) = ((u.map q).1.2, (u.map q).2) := by
    have hq := hPush q
    change planarGaugeMotion W (τ q) (v q) = u.map q at hq
    have hp := congrArg (fun p' : Target ↦ (p'.1.2, p'.2)) hq
    change ((v q).1.2, (v q).2) = ((u.map q).1.2, (u.map q).2) at hp
    exact hp
  have hv₀ (q : Square) : v₀ q = (u.map q).1.2.1 := by
    have h := congrArg (fun a : (UnitSphere × UnitSphere) × (D → UnitSphere) ↦ a.1.1) (hSphere q)
    exact h
  have hv₁ (q : Square) : v₁ q = (u.map q).1.2.2 := by
    have h := congrArg (fun a : (UnitSphere × UnitSphere) × (D → UnitSphere) ↦ a.1.2) (hSphere q)
    exact h
  have hvD (q : Square) : vD q = (u.map q).2 := by
    have h := congrArg Prod.snd (hSphere q)
    exact h
  let j₀ : Target → (Fin 3 → ℝ) := fun z ↦ raw z.1.2.1
  let j₁ : Target → (Fin 3 → ℝ) := fun z ↦ raw z.1.2.2
  let jD (j : D) : Target → (Fin 3 → ℝ) := fun z ↦ raw (z.2 j)
  have hj₀ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ j₀ := contMDiff_unitSphere_raw.comp
    (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst))
  have hj₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ j₁ := contMDiff_unitSphere_raw.comp
    (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_fst))
  have hjD (j : D) : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (jD j) := contMDiff_unitSphere_raw.comp
    ((contMDiff_apply (i := j)).comp contMDiff_snd)
  have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d
  have hn : ∀ᶠ s in endFilter d, 0 ≤ ρ s := Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  have he₀ (t : ChordInterval) : v₀ (endFace d,t) = x.1.2.1 :=
    (hv₀ _).trans (congrArg (fun y : Target ↦ y.1.2.1) (hFace t))
  have he₁ (t : ChordInterval) : v₁ (endFace d,t) = x.1.2.2 :=
    (hv₁ _).trans (congrArg (fun y : Target ↦ y.1.2.2) (hFace t))
  have heD (t : ChordInterval) : vD (endFace d,t) = x.2 :=
    (hvD _).trans (congrArg Prod.snd (hFace t))
  have hEq₀ : raw ∘ stripMap v₀ = j₀ ∘ stripMap u.map :=
    funext fun z ↦ congrArg raw (hv₀ (stripParameter z.1,chordParameter z.2))
  have hEq₁ : raw ∘ stripMap v₁ = j₁ ∘ stripMap u.map :=
    funext fun z ↦ congrArg raw (hv₁ (stripParameter z.1,chordParameter z.2))
  have hEqD (j : D) : (fun z ↦ raw (stripMap vD z j)) = jD j ∘ stripMap u.map :=
    funext fun z ↦ congrArg raw (congrFun (hvD (stripParameter z.1,chordParameter z.2)) j)
  obtain ⟨C₀,hC₀,hRaw₀⟩ := ContinuationEndJetsAt.stationaryPhysicalFirstJet
    u d g hJets x hChord j₀ hj₀
  obtain ⟨C₁,hC₁,hRaw₁⟩ := ContinuationEndJetsAt.stationaryPhysicalFirstJet
    u d g hJets x hChord j₁ hj₁
  have hR₀ : ∀ᶠ s in endFilter d, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (raw ∘ stripMap v₀) Floer.closedStrip (s,t) ∧
      ‖(raw ∘ stripMap v₀) (s,t) - raw x.1.2.1‖ +
        ‖fderivWithin ℝ (raw ∘ stripMap v₀) Floer.closedStrip (s,t)‖ ≤ C₀*ρ s := by
    rw [hEq₀]
    exact hRaw₀
  have hR₁ : ∀ᶠ s in endFilter d, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (raw ∘ stripMap v₁) Floer.closedStrip (s,t) ∧
      ‖(raw ∘ stripMap v₁) (s,t) - raw x.1.2.2‖ +
        ‖fderivWithin ℝ (raw ∘ stripMap v₁) Floer.closedStrip (s,t)‖ ≤ C₁*ρ s := by
    rw [hEq₁]
    exact hRaw₁
  have hRD (j : D) : ∃ B > (0 : ℝ), ∀ᶠ s in endFilter d, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ raw (stripMap vD z j)) Floer.closedStrip (s,t) ∧
      ‖raw (stripMap vD (s,t) j) - raw (x.2 j)‖ +
      ‖fderivWithin ℝ (fun z ↦ raw (stripMap vD z j)) Floer.closedStrip (s,t)‖ ≤ B*ρ s := by
    change ∃ B > (0 : ℝ), ∀ᶠ s in endFilter d, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ raw (stripMap vD z j)) Floer.closedStrip (s,t) ∧
      ‖(fun z ↦ raw (stripMap vD z j)) (s,t) - raw (x.2 j)‖ +
      ‖fderivWithin ℝ (fun z ↦ raw (stripMap vD z j)) Floer.closedStrip (s,t)‖ ≤ B*ρ s
    rw [hEqD j]
    exact ContinuationEndJetsAt.stationaryPhysicalFirstJet u d g hJets x hChord (jD j) (hjD j)
  obtain ⟨P₀,hP₀,hEnd₀,hProf₀⟩ := hT₀.exists_end_C1 d he₀ hρ hC₀ hR₀
  obtain ⟨P₁,hP₁,hEnd₁,hProf₁⟩ := hT₁.exists_end_C1 d he₁ hρ hC₁ hR₁
  have hF₀ : CobordismFixedBoundaryMatrixProfile T₀.matrix d ρ := ⟨hEnd₀,P₀,hP₀,hProf₀⟩
  have hF₁ : CobordismFixedBoundaryMatrixProfile T₁.matrix d ρ := ⟨hEnd₁,P₁,hP₁,hProf₁⟩
  let A₀ := continuationRetainedCertFrameSphere v₀ T₀
  let A₁ := continuationRetainedCertFrameSphere v₁ T₁
  let AD := continuationRetainedCertFrameSphereProduct vD Td
  have hA₀ : CobordismFixedBoundaryMatrixProfile A₀.matrix d ρ :=
    hF₀.comp T₀.smooth _ (contDiff_continuationRetainedReadRotation _) hρ
  have hA₁ : CobordismFixedBoundaryMatrixProfile A₁.matrix d ρ :=
    hF₁.comp T₁.smooth _ (contDiff_continuationRetainedReadRotation _) hρ
  have hAD : CobordismFixedBoundaryMatrixProfile AD.matrix d ρ := by
    have h : CobordismFixedBoundaryMatrixProfile Td.matrixMap d ρ :=
      Td.exists_certified_end_C1 hTd d heD hρ hn hRD
    exact h.comp Td.matrixMap_smooth _ (contDiff_continuationRetainedReadProductRotation _) hρ
  let P := cobordismFixedBoundary_complexFrame p
  have hP : CobordismFixedBoundaryMatrixProfile P.matrix d ρ :=
    CobordismFixedBoundaryMatrixProfile.const _ d hn
  let G := (P.prodMap (A₀.prodMap A₁)).prodMap AD
  have hG : CobordismFixedBoundaryMatrixProfile G.matrix d ρ :=
    fixedBoundary_ambientProdProfile _ _ hr
      (fixedBoundary_ambientProdProfile _ _ hr hP
        (fixedBoundary_ambientProdProfile A₀ A₁ hr hA₀ hA₁)) hAD
  have he : F.matrix = G.matrix := ContinuousMap.ext hMat
  exact he.symm ▸ hG

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_sameCertifiedFrame_signedMatrixProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_sameCertifiedFrame_signedMatrixProfile

end JainFirst.Unconditional.ContinuationActualIndex
