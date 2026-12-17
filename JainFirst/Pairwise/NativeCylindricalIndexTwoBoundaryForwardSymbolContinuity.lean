module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
public import JainFirst.Analysis.LocalHadamardFactor
import all JainFirst.Native.StripSpatialSection

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The canonical symbol obtained by reading the actual stitched finite
coefficients is the exact numerical symbol of every retained original
three-region packet. Hence norm continuity of the true bounded
background gives norm continuity of the original symbol, not that of
a replacement completed section. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

local instance forwardSymbolFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Square,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (eL eR : E ≃L[ℝ] E)
  (B : Bool → Submodule ℝ E)

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ S T eL eR B ℓ)
local notation "Φ" ℓ:max => (DirectSplice.coordinate ψ S T eL eR ℓ)
local notation "Γ" ℓ:max => (DirectSplice.movingFrame ψ S T eL eR ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)
local notation "ClosedBuffer" => (Set.prod (Icc (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Middle" => (Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Window" => (Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1))

local notation "Jet" => (E × E × E)
local notation "Symbol" => (Lp (Jet →L[ℝ] E) (⊤ : ℝ≥0∞) ν)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Whole" => ((ℝ × ℝ) × Jets × TimedJet × Jets)
local notation "Jc" => (cobordismFixedBoundary_endComplex A ψ)

section FocusedReadout
variable {A X Y Z : Type} [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- Pair the actual bounded background with a bounded fibre section. -/
@[expose] def forwardSymbolBoundedPair (f : A →ᵇ X) (g : A →ᵇ Y) : A →ᵇ (X × Y) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun a ↦ (f a, g a))
    (f.continuous.prodMk g.continuous) (max ‖f‖ ‖g‖)
    (fun a ↦ by simpa only [Prod.norm_def] using max_le_max (f.norm_coe_le_norm a) (g.norm_coe_le_norm a))

@[simp] theorem forwardSymbolBoundedPair_apply (f : A →ᵇ X) (g : A →ᵇ Y) (a : A) :
    forwardSymbolBoundedPair f g a = (f a, g a) := rfl

private theorem continuous_forwardSymbolBoundedPair :
    Continuous (fun p : (A →ᵇ X) × (A →ᵇ Y) ↦ forwardSymbolBoundedPair p.1 p.2) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro p q
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro a
  change max (dist (p.1 a) (q.1 a)) (dist (p.2 a) (q.2 a)) ≤ max (dist p.1 q.1) (dist p.2 q.2)
  exact max_le_max (BoundedContinuousFunction.dist_coe_le_dist a)
    (BoundedContinuousFunction.dist_coe_le_dist a)

private theorem forwardSymbolBoundedPair_closure_range (f : A →ᵇ X) (g : A →ᵇ Y) :
    closure (range (forwardSymbolBoundedPair f g)) ⊆
      closure (range f) ×ˢ closedBall (0 : Y) ‖g‖ := by
  apply closure_minimal _ (isClosed_closure.prod isClosed_closedBall)
  rintro _ ⟨a, rfl⟩
  refine ⟨subset_closure (mem_range_self a), ?_⟩
  simpa only [forwardSymbolBoundedPair_apply, mem_closedBall, dist_zero_right] using
    g.norm_coe_le_norm a

/-- A background with admissible closed range and a fibre field in the
supremum-norm ball give an admissible pair in the original coefficient domain. -/
private theorem forwardSymbolBoundedPair_mem_domain {U : Set X} {r : ℝ}
    {f : A →ᵇ X} (hf : f ∈ boundedCompositionDomain U)
    {g : A →ᵇ Y} (hg : g ∈ ball 0 r) :
    forwardSymbolBoundedPair f g ∈ boundedCompositionDomain (U ×ˢ ball 0 r) := by
  intro p hp
  have h := forwardSymbolBoundedPair_closure_range f g hp
  refine ⟨hf h.1, ?_⟩
  have hgr : ‖g‖ < r := by simpa only [mem_ball, dist_zero_right] using hg
  exact (closedBall_subset_ball hgr) h.2

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
  [ProperSpace X] [ProperSpace Y]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
/-- On the admissible neck and fibre domain the bounded readout is the
literal finite-dimensional coefficient at every base point. -/
private theorem forwardSymbolBoundedReadout_apply
    (C : X × Y → Z) {U : Set X} {r : ℝ}
    (hC : ContinuousOn C (U ×ˢ ball 0 r))
    {b : A →ᵇ X} (hb : b ∈ boundedCompositionDomain U)
    {x : A →ᵇ Y} (hx : x ∈ ball 0 r) (z : A) :
    boundedOpenComposition C (U ×ˢ ball 0 r) hC
      (forwardSymbolBoundedPair b x) z = C (b z, x z) :=
  boundedOpenComposition_apply C (U ×ˢ ball 0 r) hC
    (forwardSymbolBoundedPair_mem_domain hb hx) z

end FocusedReadout

section FocusedSymbol
variable {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficient of the genuine center derivative is smooth on the
same finite feature domain and displacement ball as the original equation. -/
private theorem forwardSymbol_contDiffOn_nonlinearCoefficient
    (G : Z × V → V →L[ℝ] V) (F : Z × V → V)
    {U : Set Z} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 r))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 r)) :
    ContDiffOn ℝ ∞ (spatialJetCoefficient G (fiberHadamardFactor F)) (U ×ˢ ball 0 r) := by
  have hB := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : V) r)
    (mem_ball_self hr) hF
  exact (contDiffOn_const.add (hG.clm_comp contDiffOn_const)).add
    (hB.clm_comp contDiffOn_const)

end FocusedSymbol

/-- At every represented long length, the SAME exact retained packet
symbol is recovered by the continuous finite-dimensional Nemytskii
readout at zero. Its equality uses the exact three-piece-to-stitched
identities of that packet, including the derivative of the zeroth
finite coefficient at zero (agreement on an actual fibre ball). -/
theorem continuous_cylindrical_retainedSymbol_of_exactBackground
    {α : Type} [TopologicalSpace α] (len : α → ℝ)
    {F₀ F₁ : Feat × E → E} {ρ : ℝ} (hρ : 0 < ρ)
    (m : α → Point →ᵇ TimedJet) (offset : α → Target) (M₀ : α → Symbol)
    (U : ∀ p, SpatialStripTube I (M := M) δ (P (len p)))
    (E₀ : ∀ p, Dom (len p) → Target) (D : ∀ p, Dom (len p) →L[ℝ] Target)
    (hPack : ∀ p, RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ (len p) ρ
      (U p) (m p) (offset p) (E₀ p) (D p) (M₀ p))
    (O : Set Whole) (hO : IsOpen O) :
    let Λ := compactChordSplice F₀ F₁ eL eR
    let G := stitchedCoefficient (exteriorPrincipal eL C₀.principal) (TimedCoefficients.principal Λ Jc)
      (exteriorPrincipal eR C₁.principal)
    let F := stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual) (TimedCoefficients.zeroth Λ Jc)
      (exteriorZeroth eR C₁.zerothResidual)
    let βold (p : α) := stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets) (shiftedCoefficientBackground (X := Jets) C₀.background (len p)) (m p)
      (shiftedCoefficientBackground (X := Jets) C₁.background (-(len p)))
    ContDiffOn ℝ ∞ G (O ×ˢ ball 0 ρ) → ContDiffOn ℝ ∞ F (O ×ˢ ball 0 ρ) →
    ∀ β : α → Point →ᵇ Whole, (∀ p, EqOn (β p) (βold p) openStrip) →
    Continuous β → (∀ p, β p ∈ boundedCompositionDomain O) →
    Continuous M₀ := by
  intro Λ G F βold hG hF β hβRead hβ hRange
  let : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] Feat) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] PairFeature) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let C := spatialJetCoefficient G (fiberHadamardFactor F)
  have hC : ContDiffOn ℝ ∞ C (O ×ˢ ball (0 : E) ρ) :=
    forwardSymbol_contDiffOn_nonlinearCoefficient G F hO hρ hG hF
  let bPair (p : α) : Point →ᵇ (Whole × E) := forwardSymbolBoundedPair (X := Whole) (Y := E) (β p) (0 : Point →ᵇ E)
  have hPair : Continuous bPair :=
    (continuous_forwardSymbolBoundedPair (X := Whole) (Y := E)).comp (hβ.prodMk continuous_const)
  have hAdmissible (p : α) : bPair p ∈ boundedCompositionDomain (O ×ˢ ball (0 : E) ρ) :=
    forwardSymbolBoundedPair_mem_domain (hRange p) (mem_ball_self hρ)
  let c (p : α) : Point →ᵇ (Jet →L[ℝ] E) :=
    boundedOpenComposition C (O ×ˢ ball (0 : E) ρ) hC.continuousOn (bPair p)
  have hc : Continuous c :=
    (contDiffOn_boundedOpenComposition (hO.prod isOpen_ball) hC).continuousOn.comp_continuous
      hPair hAdmissible
  let Q (p : α) := BoundedContinuousFunction.toLpTop ν ℝ (c p)
  have hQ : Continuous Q := (BoundedContinuousFunction.toLpTop ν ℝ).continuous.comp hc
  apply hQ.congr
  intro p
  apply Lp.ext
  obtain ⟨hRad,_,_,_,_,_,_,_,_,_,_,hSymbol,hStitch⟩ := hPack p
  filter_upwards [BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) (c p),hSymbol,openStrip_ae]
    with z hz hSym hzOpen
  apply ContinuousLinearMap.ext
  intro j
  have hRead : c p z = C (β p z,0) :=
    forwardSymbolBoundedReadout_apply C hC.continuousOn (hRange p) (mem_ball_self hρ) z
  have hDom : (β p z,0) ∈ O ×ˢ ball (0 : E) ρ :=
    ⟨hRange p (subset_closure (mem_range_self z)),mem_ball_self hρ⟩
  let Z := literalPiecewiseCoefficient (shiftedCoefficientBackground (X := Jets) C₀.background (len p)) (m p)
    (shiftedCoefficientBackground (X := Jets) C₁.background (-(len p))) (exteriorZeroth eL C₀.zerothResidual)
    (TimedCoefficients.zeroth Λ Jc) (exteriorZeroth eR C₁.zerothResidual)
  have hZ : (fun y ↦ F (β p z,y)) =ᶠ[𝓝 (0 : E)] Z z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (U p).radius_pos)] with y hy
    rw [hβRead p hzOpen]
    exact (hStitch z hzOpen y hy).2
  have hFD : fiberHadamardFactor F (β p z,(0 : E)) = fderiv ℝ (Z z) 0 :=
    (fiberHadamardFactor_zero F (β p z)).trans hZ.fderiv_eq
  have hJ := (hStitch z hzOpen 0 (mem_ball_self (U p).radius_pos)).1
  change G (βold p z,0) = _ at hJ
  change Q p z j = M₀ p z j
  rw [hz,hRead,spatialJetCoefficient_apply,hFD,hβRead p hzOpen,hJ]
  exact (hSym j).symm

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuous_cylindrical_retainedSymbol_of_exactBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuous_cylindrical_retainedSymbol_of_exactBackground
