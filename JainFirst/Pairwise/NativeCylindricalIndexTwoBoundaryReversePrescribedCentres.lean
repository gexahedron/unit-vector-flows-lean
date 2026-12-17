module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryProfiles
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseCenterOrder

/-! Any actual prescribed nonstationary two-level broken limit has
its two ordered centers captured by the same extracted profile chain.
In particular the residual-mass control holds around the originally
prescribed centers of those very two full-chord strips. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness JainFirst.Unconditional.Gluing
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance reversePrescribedCentresExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)


local notation "Point" => ℝ × ℝ

include hRange₀ hRange₁ in
/-- Identify the original first and last centers, in order, of the
certified exhaustive extraction of a sequence with a given geometric
broken limit. The copied compact profiles are the prescribed actual
full-chord strips, not merely two unspecified representatives with
matching energies. No new extraction or choice of strips is made. -/
theorem prescribed_broken_centres_captured_by_exhaustiveProfiles
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : Xₘ D → W} (he : Isometry e) (he' : IsImmersion (Iₘ D) 𝓘(ℝ,W) ∞ e)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set (Xₘ D)} (hK : IsCompact K)
    {input middle output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output) (hwK : ∀ n, range (w n).map ⊆ K) {Menergy : ℝ}
    (hEnergy : ∀ n, (w n).energy ≤ Menergy)
    (C : ExhaustiveProfiles D w) (hTwo : C.length ≤ 1)
    (u : Strip A middle output) (v : Strip A input middle) (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hBroken : StripBrokenConverges A w u v) :
    C.length = 1 ∧ ∃ (a b : ℕ → ℝ) (B0 B1 : ℝ),
      0 ≤ B0 ∧ 0 ≤ B1 ∧ Tendsto (fun n ↦ b n-a n) atTop atTop ∧
      (∀ᶠ n in atTop, |a n-C.center 0 n| ≤ B0 ∧ |b n-C.center (Fin.last C.length) n| ≤ B1) ∧
      (∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
        TendstoUniformlyOn (fun n z ↦ stripMap (w (C.subsequence n)).map (z+(a n,0)))
          (stripMap u.map) atTop K ∧
        TendstoUniformlyOn (fun n z ↦ stripMap (w (C.subsequence n)).map (z+(b n,0)))
          (stripMap v.map) atTop K) ∧
      ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s,
        R ≤ |s-a n| → R ≤ |s-b n| → (w (C.subsequence n)).longitudinalWindowMass s 2 < ε := by
  obtain ⟨mid,neck,hneck,hWin,_⟩ := hBroken
  let a (n : ℕ) := mid (C.subsequence n)-neck (C.subsequence n)
  let b (n : ℕ) := mid (C.subsequence n)+neck (C.subsequence n)
  have hGap : Tendsto (fun n ↦ b n-a n) atTop atTop := by
    have hEq : (fun n ↦ b n-a n) = fun n ↦ 2*neck (C.subsequence n) := by
      funext n
      simp only [a,b]
      ring
    rw [hEq]
    exact (hneck.comp C.strictMono.tendsto_atTop).const_mul_atTop (by norm_num)
  let w' := w ∘ C.subsequence
  have hWin' (K : Set Point) (hK : IsCompact K) (hKS : K ⊆ closedStrip) :
      TendstoUniformlyOn (fun n z ↦ stripMap (w' n).map (z+(a n,0))) (stripMap u.map) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripMap (w' n).map (z+(b n,0))) (stripMap v.map) atTop K := by
    obtain ⟨hL,hR⟩ := hWin K hK hKS
    exact ⟨Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ C.strictMono.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.1 hL ε hε)),
      Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ C.strictMono.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.1 hR ε hε))⟩
  obtain ⟨s₀,t₀,ε₀,ht₀,hε₀,hWide₀⟩ := eventually_cylindrical_width_of_shiftedCompactLimit
    u hu hDisc w' a (fun K hK hKS ↦ (hWin' K hK hKS).1)
  obtain ⟨s₁,t₁,ε₁,ht₁,hε₁,hWide₁⟩ := eventually_cylindrical_width_of_shiftedCompactLimit
    v hv hDisc w' b (fun K hK hKS ↦ (hWin' K hK hKS).2)
  obtain ⟨B0,hB0,hA⟩ := eventually_cylindrical_width_near_exhaustiveCentre he he'
    (hω D) (j₀ := j₀) (j₁ := j₁) hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hK hZero
    w' (fun n ↦ hwK (C.subsequence n)) (fun n ↦ hEnergy (C.subsequence n))
    C.center C.residual_small (fun n ↦ a n+s₀) ht₀ hε₀ hWide₀
  obtain ⟨B1,hB1,hB⟩ := eventually_cylindrical_width_near_exhaustiveCentre he he'
    (hω D) (j₀ := j₀) (j₁ := j₁) hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hK hZero
    w' (fun n ↦ hwK (C.subsequence n)) (fun n ↦ hEnergy (C.subsequence n))
    C.center C.residual_small (fun n ↦ b n+s₁) ht₁ hε₁ hWide₁
  have bound (x y s B : ℝ) (h : |x+s-y| ≤ B) : |x-y| ≤ B+|s| := by
    have hEq : x-y = (x+s-y)+(-s) := by ring
    rw [hEq]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have ha : ∀ᶠ n in atTop, ∃ i, |a n-C.center i n| ≤ B0+|s₀| :=
    hA.mono fun n hn ↦ by
      obtain ⟨i,hi⟩ := hn
      exact ⟨i,bound _ _ _ _ hi⟩
  have hb : ∀ᶠ n in atTop, ∃ i, |b n-C.center i n| ≤ B1+|s₁| :=
    hB.mono fun n hn ↦ by
      obtain ⟨i,hi⟩ := hn
      exact ⟨i,bound _ _ _ _ hi⟩
  obtain ⟨hOne,hNear⟩ := cylindrical_ordered_twoCentre_capture hTwo C.center C.ordered a b hGap ha hb
  have h0 : 0 ≤ B0+|s₀| := by positivity
  have h1 : 0 ≤ B1+|s₁| := by positivity
  exact ⟨hOne,a,b,B0+|s₀|,B1+|s₁|,h0,h1,hGap,hNear,hWin',
    cylindrical_prescribedCentres_residual_small hOne C.center a b h0 h1 hNear
      (fun n s ↦ (w' n).longitudinalWindowMass s 2) C.residual_small⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.prescribed_broken_centres_captured_by_exhaustiveProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.prescribed_broken_centres_captured_by_exhaustiveProfiles

