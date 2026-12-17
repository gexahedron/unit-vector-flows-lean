module

public import JainFirst.Pairwise.TrineHeightGluingMiddle
public import JainFirst.Pairwise.TrineSpatialGluingFibreRadius
public import JainFirst.Floer.V4.PairExistence.CompactSpliceTailNeighborhood
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice
import all JainFirst.Floer.V4.PairExistence.CompactSpliceTailNeighborhood

/-!
# Uniform nonlinear neck coordinates for original trine component tubes

The original finite physical readouts have a uniformly injective fibre
splice on one open feature neighbourhood and one positive radius. Both
input displacements stay in their original component balls. The entire
middle half of every sufficiently long neck lies in that neighbourhood.
The true common middle Jacobian retains its Hamiltonian time dependence.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

/-- Actual original component readouts supply the common open neck domain
and radius. No limiting-Jacobian alignment or fibre inverse is assumed. -/
theorem exists_trineHeight_compactNeck_ball
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
    (input middle output : HamiltonianChord D globalTrine globalEquators)
    (u : Strip D middle output) (v : Strip D input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.map))
    (hCertT : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCertS : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix)
    (ψ : Chart) (hx : middle.val chordStart ∈ ψ.source)
    (hzero : ψ (middle.val chordStart) = 0)
    (hFrame : partialChartFrame ψ (middle.val chordStart) hx =
      tangentSpaceCastModel I₃ (middle.val chordStart))
    (r₀ r₁ rChart : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hrChart : 0 < rChart) :
    let a := trineSpatialFeatures u.map T
    let b := trineSpatialFeatures v.map S
    let F₀ := trineGluingChordReadout u.map D ψ
    let F₁ := trineGluingChordReadout v.map D ψ
    let O₀ := trineGluingChordReadoutDomain u.map D ψ
    let O₁ := trineGluingChordReadoutDomain v.map D ψ
    ∃ (eL eR : Fibre ≃L[ℝ] Fibre) (W : Set PairFeatures) (r : ℝ), IsOpen W ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (compactChordSplice F₀ F₁ eL eR) (W ×ˢ ball 0 r) ∧
      (∀ᶠ ℓ : ℝ in atTop, ∀ (s : ℝ) (t : ChordInterval), |s| ≤ ℓ/2 →
        (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s) ∈ W) ∧
      ∀ q ∈ W,
        q ∈ compactChordSpliceBase F₀ F₁ O₀ O₁ ∧
        InjOn (fun x : Fibre ↦ compactChordSplice F₀ F₁ eL eR (q,x)) (ball 0 r) ∧
        ∀ x ∈ ball (0 : Fibre) r,
          (compactChordSpliceLeft F₀ F₁ eL eR (q,x)) ∈ O₀ ∧
          (compactChordSpliceRight F₀ F₁ eL eR (q,x)) ∈ O₁ ∧
          (compactChordSpliceLeft F₀ F₁ eL eR (q,x)).2 ∈ ball 0 r₀ ∧
          (compactChordSpliceRight F₀ F₁ eL eR (q,x)).2 ∈ ball 0 r₁ ∧
          compactChordSplice F₀ F₁ eL eR (q,x) ∈ ball 0 rChart ∧
          (fiberDerivative (compactChordSplice F₀ F₁ eL eR) (q,x)).IsInvertible := by
  intro a b F₀ F₁ O₀ O₁
  obtain ⟨eL,eR,hMiddle⟩ := exists_trineHeight_middleFibre_alignment ε hε hπ D hH hRound
    input middle output u v T S hCertT hCertS ψ hx hzero hFrame
  let FV := compactChordSplice F₀ F₁ eL eR

  let L := O₀ ∩ (Prod.snd : Features × Fibre → Fibre) ⁻¹' ball 0 r₀
  let R := O₁ ∩ (Prod.snd : Features × Fibre → Fibre) ⁻¹' ball 0 r₁
  have hL : IsOpen L := (isOpen_trineGluingChordReadoutDomain u.map D ψ).inter (isOpen_ball.preimage continuous_snd)
  have hR : IsOpen R := (isOpen_trineGluingChordReadoutDomain v.map D ψ).inter (isOpen_ball.preimage continuous_snd)
  let B := compactChordSpliceBase F₀ F₁ L R
  let O : Set (PairFeatures × Fibre) := Prod.fst ⁻¹' B ∩ (compactChordSpliceLeft F₀ F₁ eL eR ⁻¹' L ∩ compactChordSpliceRight F₀ F₁ eL eR ⁻¹' R)
  have hOpen : IsOpen O ∧ ContDiffOn ℝ ∞ FV O :=
    compactChordSplice_open_smooth F₀ F₁ eL eR L R hL hR
      ((contDiffOn_trineGluingChordReadout u.map D ψ).mono inter_subset_left)
      ((contDiffOn_trineGluingChordReadout v.map D ψ).mono inter_subset_left)
  let Ω := O ∩ FV ⁻¹' ball 0 rChart
  have hP : IsOpen Ω := hOpen.2.continuousOn.isOpen_inter_preimage hOpen.1 isOpen_ball
  let f (w : ChordInterval × ℝ) : PairFeatures :=
    (a (chordFinish,w.1),b (chordStart,w.1),w.2)
  have hf : Continuous f :=
    ((a).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
      (((b).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  let K := f '' ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hf
  have hKp (q : PairFeatures) (hq : q ∈ K) : (q,(0 : Fibre)) ∈ Ω := by
    rcases hq with ⟨⟨t,β⟩,_,rfl⟩
    obtain ⟨h₀, h₁, hψ₀, hψ₁, hK₀, hK₁, _, _⟩ := hMiddle t
    have hAtL : (a (chordFinish,t),0) ∈ L := ⟨h₀,mem_ball_self hr₀⟩
    have hAtR : (b (chordStart,t),0) ∈ R := ⟨h₁,mem_ball_self hr₁⟩
    refine ⟨⟨⟨hAtL,hAtR,hK₀,hK₁⟩,?_⟩,?_⟩
    · simpa only [mem_inter_iff,mem_preimage,compactChordSpliceLeft,compactChordSpliceRight,f,map_zero]
        using And.intro hAtL hAtR
    · change FV (f (t,β),0) ∈ ball 0 rChart
      change F₀ (a (chordFinish, t), 0) = 0 at hψ₀
      change F₁ (b (chordStart, t), 0) = 0 at hψ₁
      simp only [FV,compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,
        f,map_zero,hψ₀,hψ₁,smul_zero,add_zero,mem_ball_self hrChart]
  have hKp' : K ×ˢ ({0} : Set Fibre) ⊆ Ω := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    have hx' : x = 0 := hx
    subst x
    exact hKp q hq
  have hInvertible (q : PairFeatures) (hq : q ∈ K) : (fiberDerivative FV (q,0)).IsInvertible := by
    have hQ := hKp q hq
    rcases hq with ⟨⟨t,β⟩,_,rfl⟩
    obtain ⟨h₀,h₁,_,_,hK₀,hK₁,hAlign₀,hAlign₁⟩ := hMiddle t
    rw [TrineGluing.fiberDerivative_compactChordSplice_eq_jacobian F₀ F₁ eL eR
      (f (t, β))
      ((((contDiffOn_trineGluingChordReadout u.map D ψ) _ h₀).contDiffAt
        ((isOpen_trineGluingChordReadoutDomain u.map D ψ).mem_nhds h₀)).differentiableAt (by simp))
      ((((contDiffOn_trineGluingChordReadout v.map D ψ) _ h₁).contDiffAt
        ((isOpen_trineGluingChordReadoutDomain v.map D ψ).mem_nhds h₁)).differentiableAt (by simp))
      (((hOpen.2.mono inter_subset_left _ hQ).contDiffAt (hP.mem_nhds hQ)).differentiableAt (by simp)) hK₀ hK₁]
    have hJac : compactChordSpliceJacobian F₀ F₁ eL eR (f (t, β)) =
        (trineSpatialInverseFlowEquiv D (middle.val chordStart) t).toContinuousLinearMap := by
      change β • (fiberDerivative F₀ (a (chordFinish, t), 0)).comp eL.toContinuousLinearMap +
        (1-β) • (fiberDerivative F₁ (b (chordStart, t), 0)).comp eR.toContinuousLinearMap = _
      rw [hAlign₀, hAlign₁, ← add_smul]
      simp
    rw [hJac]
    exact ⟨trineSpatialInverseFlowEquiv D (middle.val chordStart) t, rfl⟩
  obtain ⟨W,r,hW,hKW,hr,hWO,hInj,hInv⟩ :=
    TrineGluing.exists_compact_invertibleFibre_radius FV hK hP (hOpen.2.mono inter_subset_left) hKp' hInvertible
  have hEventually := eventually_two_compactTails_mem_of_isOpen a b hW
    (fun t β hβ ↦ hKW ⟨(t,β),⟨mem_univ _,hβ⟩,rfl⟩)
  refine ⟨eL,eR,W,r,hW,hr,hOpen.2.mono (hWO.trans inter_subset_left),?_,?_⟩
  · filter_upwards [hEventually] with ℓ hℓ s t hs
    exact hℓ s t _ hs ⟨pregluingCutoff_nonneg s,pregluingCutoff_le_one s⟩
  · intro q hq
    have hBase : q ∈ B := (hWO (show (q,0) ∈ W ×ˢ ball (0 : Fibre) r from ⟨hq,mem_ball_self hr⟩)).1.1
    refine ⟨⟨hBase.1.1,hBase.2.1.1,hBase.2.2⟩,hInj _ hq,fun x hx ↦ ?_⟩
    have hTarget := hWO (show (q,x) ∈ W ×ˢ ball (0 : Fibre) r from ⟨hq,hx⟩)
    exact ⟨hTarget.1.2.1.1,hTarget.1.2.2.1,hTarget.1.2.1.2,hTarget.1.2.2.2,hTarget.2,hInv _ hq _ hx⟩


end JainFirst.Pairwise.TrineAmbient
