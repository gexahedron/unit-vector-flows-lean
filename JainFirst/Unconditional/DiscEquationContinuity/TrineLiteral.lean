module

public import JainFirst.Unconditional.DiscEquationContinuity.TrineData
public import JainFirst.Unconditional.DiscEquationContinuity.Readers
public import JainFirst.Unconditional.DiscScaleFrames.Main
public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach

/-!
# The literal local-S equation in the fixed Banach model

The parameter retains the actual source readers, the physical coefficient
background, and the original nonzero centre. The model agrees with the full
measured equation through exactly the scale frames previously retained.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscEquationContinuity

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear DiscScaleFrames
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open _root_.JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section AbstractReadback

local notation "Pt" => ℝ × ℝ
local notation "μ₀" => ((volume : Measure Pt).restrict Floer.openStrip)

/-- The model comparison uses only the literal almost-everywhere equation
and the exact reader identities. Its proof is independent of every retained
geometric construction and of the realization of the source normed space. -/
private theorem equation_eq_restored_of_readbacks
    {X₁ Z₁ V₁ : Type}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [ProperSpace Z₁]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [ProperSpace V₁]
    (G H : Z₁ × V₁ → V₁ →L[ℝ] V₁) (U : Set Z₁) (r : ℝ)
    (hG : ContinuousOn G (U ×ˢ ball (0 : V₁) r))
    (hH : ContinuousOn H (U ×ˢ ball (0 : V₁) r))
    (p : RestoredBanachParameter X₁ Z₁ V₁) (u : X₁) (e : Lp V₁ 4 μ₀)
    (β : Pt → Z₁) (value rawDs rawDt rawD0 : Pt → V₁) (offset : Lp V₁ 4 μ₀)
    (hDomain : (p,u) ∈ restoredParameterDomain (X := X₁) (Z := Z₁) (V := V₁) U r)
    (hEquation : e =ᵐ[μ₀] fun z ↦ offset z + rawDs z +
      G (β z,value z) (rawDt z) + H (β z,value z) (rawD0 z))
    (hBackground : ∀ z ∈ Floer.closedStrip, p.1 z = β z)
    (hValue : ∀ z ∈ Floer.closedStrip, p.2.1 u z = value z)
    (hOffset : p.2.2.2 = offset)
    (hReaders : ∀ᵐ z ∂μ₀,
      p.2.2.1.1 u z = rawDs z ∧ p.2.2.1.2.1 u z = rawDt z ∧
        p.2.2.1.2.2 u z = rawD0 z) :
    e = restoredBanachEquation (X := X₁) (Z := Z₁) (V := V₁) G H U r hG hH (p,u) := by
  have hm := NativeTrineRestoredEquation.equation_ae
    (A := RestoredBanachParameter X₁ Z₁ V₁) (X := X₁) (Z := Z₁) (V := V₁)
    (fun p : RestoredBanachParameter X₁ Z₁ V₁ ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ p.2.2.1.1) (fun p ↦ p.2.2.1.2.1) (fun p ↦ p.2.2.1.2.2)
    (fun p ↦ p.2.2.2) G H U r hG hH p u hDomain
  change restoredBanachEquation (X := X₁) (Z := Z₁) (V := V₁) G H U r hG hH (p,u)
    =ᵐ[μ₀] fun z ↦ p.2.2.2 z + p.2.2.1.1 u z +
      G (p.1 z,p.2.1 u z) (p.2.2.1.2.1 u z) +
      H (p.1 z,p.2.1 u z) (p.2.2.1.2.2 u z) at hm
  apply Lp.ext
  filter_upwards [hEquation,hm,hReaders,Floer.openStrip_ae] with z hez hmz hjz hz
  rw [hez,hmz,hOffset,hBackground z (Ioo_subset_Icc_self hz),
    hValue z (Ioo_subset_Icc_self hz),hjz.1,hjz.2.1,hjz.2.2]

end AbstractReadback

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOriginalTrineDiscCarrier F aL)
  (node : ℝ) (hδ : 0 ≤ δ) (hεL : 0 < εL) (hπ : εL < Real.pi)
  (a₀ : Ioi (0 : ℝ))

local notation "Point" => ℝ × ℝ
local notation "Fibre" => TrineArcFibre
local notation "Bkg" => ℝ × TrineSpatialJetFeatures
local notation "Pos" => Ioi (0 : ℝ)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "side" => j.2.1
local notation "D" => DiscScaleFrames.trineFrames W hδ hεL hπ j.1 side j.2.2 node a₀
local notation "SectionAt" a:max => W.trineMeasured j.1 side j.2.2 node
  (a : Pos).val (a : Pos).property
local notation "Source" => FaceConformalW1p side node a₀.val δ
  (W.trineMeasured j.1 side j.2.2 node a₀.val a₀.property).native.chart.planes
local notation "Params" => RestoredBanachParameter Source Bkg Fibre

local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre
local instance : ProperSpace Bkg := FiniteDimensional.proper ℝ Bkg

/-- The actual local-S scale parameter for the restored Banach equation. -/
def trineRestoredParameter (Y : Pos → Point →ᵇ Bkg) (O : Pos → StripLp (E := Fibre) 4)
    (a : (D).gauge.neighborhood) : Params := by
  let vRead : Source →L[ℝ] (Point →ᵇ Fibre) :=
    valueReader (E := Fibre)
      (Q := fun b : Pos ↦ W.trineMeasured j.1 side j.2.2 node b.val b.property)
      (a₀ := a₀) D a
  let dsRead : Source →L[ℝ] StripLp (E := Fibre) 4 :=
    dsReader (E := Fibre)
      (Q := fun b : Pos ↦ W.trineMeasured j.1 side j.2.2 node b.val b.property)
      (a₀ := a₀) D a
  let dtRead : Source →L[ℝ] StripLp (E := Fibre) 4 :=
    dtReader (E := Fibre)
      (Q := fun b : Pos ↦ W.trineMeasured j.1 side j.2.2 node b.val b.property)
      (a₀ := a₀) D a
  let d0Read : Source →L[ℝ] StripLp (E := Fibre) 4 :=
    d0Reader (E := Fibre)
      (Q := fun b : Pos ↦ W.trineMeasured j.1 side j.2.2 node b.val b.property)
      (a₀ := a₀) D a
  exact ⟨Y a.val, ⟨vRead, ⟨⟨dsRead, ⟨dtRead, d0Read⟩⟩, O a.val⟩⟩⟩

/-- Each slot is continuous in the actual operator or target norm. -/
theorem continuous_trineRestoredParameter
    (Y : Pos → Point →ᵇ Bkg) (O : Pos → StripLp (E := Fibre) 4)
    (hY : Continuous Y) (hO : Continuous O) :
    Continuous (trineRestoredParameter W j node hδ hεL hπ a₀ Y O) := by
  obtain ⟨hDs,hDt,hD0,hValue⟩ := continuous_readers (E := Fibre)
    (Q := fun b : Pos ↦ W.trineMeasured j.1 side j.2.2 node b.val b.property)
    (a₀ := a₀) D
  exact (hY.comp continuous_subtype_val).prodMk
    (hValue.prodMk ((hDs.prodMk (hDt.prodMk hD0)).prodMk
      (hO.comp continuous_subtype_val)))

set_option diagnostics true in
/-- Internal comparison with the coefficient regularity proofs kept as
parameters, so the substantial readback proof does not normalize their
concrete retained-world constructions. -/
private theorem trineEquation_eq_banach_of_contDiff
    (hW : W.PhysicalDomains)
    (Y : Pos → Point →ᵇ Bkg) (O : Pos → StripLp (E := Fibre) 4)
    {U : Set Bkg} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (trineFixedPhysicalPrincipal j)
      (U ×ˢ ball (0 : Fibre) W.radius))
    (hZ : ContDiffOn ℝ ∞ (trineFixedPhysicalZeroth j)
      (U ×ˢ ball (0 : Fibre) W.radius))
    (a : (D).gauge.neighborhood) (u : Source)
    (hY : ∀ z ∈ Floer.closedStrip,
      Y a.val z = trineActualScaledBackground W j node a.val.val a.val.property z)
    (hO : O a.val = trineFlatOffset W j node a.val.val a.val.property)
    (hu : (D).source a u ∈ (W.trineMeasured j.1 side j.2.2 node a.val.val a.val.property).region)
    (hDomain : ((trineRestoredParameter W j node hδ hεL hπ a₀ Y O a,u) : Params × Source) ∈
      restoredParameterDomain (X := Source) (Z := Bkg) (V := Fibre) U W.radius) :
    let hHad := contDiffOn_fiberHadamardFactor hU isOpen_ball
      (convex_ball (0 : Fibre) W.radius) (mem_ball_self W.radius_pos) hZ
    flatEquation (E := Fibre) (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a u =
      restoredBanachEquation (X := Source) (Z := Bkg) (V := Fibre)
        (trineFixedPhysicalPrincipal j)
        (fiberHadamardFactor (trineFixedPhysicalZeroth j)) U W.radius
        hG.continuousOn hHad.continuousOn
        ((trineRestoredParameter W j node hδ hεL hπ a₀ Y O a,u) : Params × Source) := by
  run_tac Lean.logInfo m!"trine literal core: proof entered"
  dsimp only
  let p : Params := trineRestoredParameter W j node hδ hεL hπ a₀ Y O a
  let hHad := contDiffOn_fiberHadamardFactor hU isOpen_ball
    (convex_ball (0 : Fibre) W.radius) (mem_ball_self W.radius_pos) hZ
  have he := trineFlatEquation_ae (X := Source)
    W j node hεL hπ hW a.val.property ((D).source a) u hu
  run_tac Lean.logInfo m!"trine literal core: actual equation readback constructed"
  have h := equation_eq_restored_of_readbacks (X₁ := Source) (Z₁ := Bkg) (V₁ := Fibre)
    (trineFixedPhysicalPrincipal j) (fiberHadamardFactor (trineFixedPhysicalZeroth j))
    U W.radius hG.continuousOn hHad.continuousOn p u
    (flatEquation (E := Fibre) (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a u)
    (trineActualScaledBackground W j node a.val.val a.val.property)
    ((SectionAt a.val).readValue ((D).source a u))
    (fun z ↦ (((D).source a u).val z).2.1)
    (fun z ↦ (((D).source a u).val z).2.2)
    (fun z ↦ (((D).source a u).val z).1)
    (trineFlatOffset W j node a.val.val a.val.property)
    hDomain he hY
    (fun z hz ↦ valueReader_eq (E := Fibre)
      (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) (z := z) D a u hz)
    hO (readers_ae (E := Fibre) (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a u)
  run_tac Lean.logInfo m!"trine literal core: generic reader bridge specialized"
  exact h

set_option maxHeartbeats 12800000 in
set_option diagnostics true in
/-- On the original retained region the smooth Banach model is exactly
 the full original measured residual, in the fixed flat target. -/
theorem trineEquation_eq_banach
    (hW : W.PhysicalDomains)
    (Y : Pos → Point →ᵇ Bkg) (O : Pos → StripLp (E := Fibre) 4)
    {U : Set Bkg} (hU : IsOpen U)
    (hCylinder : U ×ˢ ball (0 : Fibre) W.radius ⊆ trineFixedPhysicalDomain j)
    (a : (D).gauge.neighborhood) (u : Source)
    (hY : ∀ z ∈ Floer.closedStrip,
      Y a.val z = trineActualScaledBackground W j node a.val.val a.val.property z)
    (hO : O a.val = trineFlatOffset W j node a.val.val a.val.property)
    (hu : (D).source a u ∈ (W.trineMeasured j.1 side j.2.2 node a.val.val a.val.property).region)
    (hDomain : ((trineRestoredParameter W j node hδ hεL hπ a₀ Y O a,u) : Params × Source) ∈
      restoredParameterDomain (X := Source) (Z := Bkg) (V := Fibre) U W.radius) :
    let g : Bkg × Fibre → Fibre →L[ℝ] Fibre := trineFixedPhysicalPrincipal j
    let f : Bkg × Fibre → Fibre := trineFixedPhysicalZeroth j
    let hg : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) W.radius) :=
      (trineFixedCoefficients_contDiff j).1.mono hCylinder
    let hf : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) W.radius) :=
      (trineFixedCoefficients_contDiff j).2.mono hCylinder
    let hh : ContDiffOn ℝ ∞ (fiberHadamardFactor f) (U ×ˢ ball (0 : Fibre) W.radius) :=
      contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) W.radius)
      (mem_ball_self W.radius_pos) hf
    flatEquation (E := Fibre) (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a u =
      restoredBanachEquation (X := Source) (Z := Bkg) (V := Fibre)
      g (fiberHadamardFactor f) U W.radius
      hg.continuousOn hh.continuousOn
        ((trineRestoredParameter W j node hδ hεL hπ a₀ Y O a,u) : Params × Source) := by
  dsimp only
  have h := trineEquation_eq_banach_of_contDiff W j node hδ hεL hπ a₀ hW Y O hU
    ((trineFixedCoefficients_contDiff j).1.mono hCylinder)
    ((trineFixedCoefficients_contDiff j).2.mono hCylinder)
    a u hY hO hu hDomain
  run_tac Lean.logInfo m!"trine literal wrapper: core application constructed"
  exact h

end JainFirst.Unconditional.DiscEquationContinuity
