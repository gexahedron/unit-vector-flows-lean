module

public import JainFirst.Pairwise.TrineHeightDecay
public import JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Pairwise.TrineHeightDecay
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# A common native decay weight for the height pair

The reference spectral frames are retained under every compatible
perturbation that is round at the four constant chords. The minimum of the
four reference gaps and the common all-orders decay rate therefore gives
one admissible weight before the perturbation is selected.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "J₀" => triangleProductStructure
local notation "T" => Icc (0 : ℝ) 1

/-- The literal reference end frames and their coercive bound are unchanged
when the height is fixed and the compatible structure is round at the chord. -/
theorem prescribedHeight_endSpectral_of_reference (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (b : Bool × Bool)
    (hJ : ∀ t ∈ T, ∀ w : TangentSpace I₃ (globalArcEndPoint b.1 b.2),
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint b.1 b.2) w =
        J₀ (globalArcEndPoint b.1 b.2) w)
    {gap : ℝ}
    (href : EndSpectralRealization (heightData ε) (B false) (B true)
      (chordFlow (heightData ε) 0)
      (prescribedHeightChord (heightData ε) ε (heightData_hamiltonian ε) b.1 b.2) gap) :
    EndSpectralRealization D (B false) (B true) (chordFlow D 0)
      (prescribedHeightChord D ε hH b.1 b.2) gap := by
  have hflow : chordFlow D 0 = chordFlow (heightData ε) 0 := by
    funext t
    rw [prescribedHeight_chordFlow D ε hH,
      prescribedHeight_chordFlow (heightData ε) ε (heightData_hamiltonian ε)]
  obtain ⟨_, frame, J, F₀, F₁, hf, hframeJ, h₀, h₁, hgap⟩ := href
  refine ⟨?_, frame, J, F₀, F₁, ?_, ?_, h₀, h₁, hgap⟩
  · intro t _
    change globalArcEndPoint b.1 b.2 = chordFlow D 0 t (globalArcEndPoint b.1 b.2)
    rw [prescribedHeight_chordFlow D ε hH, trineInterpolatedFlow_endpoint]
  · intro t ht w
    change frame t (mfderiv I₃ I₃ (chordFlow D 0 t) (globalArcEndPoint b.1 b.2) w) = frame 0 w
    have hft : frame t (mfderiv I₃ I₃ (chordFlow (heightData ε) 0 t)
        (globalArcEndPoint b.1 b.2) w) = frame 0 w := hf t ht w
    exact (congrArg (fun f : TrineProduct → TrineProduct ↦
      frame t (mfderiv I₃ I₃ f (globalArcEndPoint b.1 b.2) w)) (congrFun hflow t)).trans hft
  · intro t ht w
    change J t (frame t w) = frame t
      (D.complexStructure.tangentEndomorphism (t, globalArcEndPoint b.1 b.2) w)
    exact (hframeJ t ht w).trans ((congrArg (frame t)
      (heightData_structure ε t (globalArcEndPoint b.1 b.2) w)).trans
        (congrArg (frame t) (hJ t ht w).symm))

/-- One positive interval of weights is chosen before the compatible datum.
Each actual chord has a genuine native spectral realization, and all actual
strips satisfy the native decay-acceptance predicate at every such weight. -/
theorem exists_trineHeight_uniform_chordDecayAcceptance_of_locallyRound
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η → ∀ (D : StripData trineProductForm),
      (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
      (∀ b : Bool × Bool,
        ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
          ∀ t ∈ T, ∀ x ∈ U, ∀ w : TangentSpace I₃ x,
            D.complexStructure.tangentEndomorphism (t, x) w = J₀ x w) →
      ∃ gap : HamiltonianChord D globalTrine globalEquators → ℝ,
        (∀ g, NativeInterface.AdmissibleWeight δ (gap g) ∧
          EndSpectralRealization D (B false) (B true) (chordFlow D 0) g (gap g)) ∧
        ∀ input output, ChordDecayAcceptance D input output δ (min (gap input) (gap output)) := by
  classical
  obtain ⟨γ, hγ, hdec⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  let R := heightData ε
  let hR := heightData_hamiltonian ε
  let c (b : Bool × Bool) := prescribedHeightChord R ε hR b.1 b.2
  have hspec (b : Bool × Bool) :
      ∃ q, EndSpectralRealization R (B false) (B true) (chordFlow R 0) (c b) q :=
    exists_endSpectralRealization_chordFlow R ambientForm_nondegenerate (B false) (B true)
      (trineArcBrane_support false) (trineArcBrane_support true)
      (prescribedHeight_nativeNondegenerate R ε hR hε hπ) (c b)
  choose q hq using hspec
  let gaps (b : Bool × Bool) := min (q b) γ
  have hreal (b : Bool × Bool) : 0 < gaps b ∧
      EndSpectralRealization R (B false) (B true) (chordFlow R 0) (c b) (gaps b) := by
    obtain ⟨hc, frame, J, F₀, F₁, hf, hJ, h₀, h₁, hgap⟩ := hq b
    have hp : 0 < gaps b := lt_min hgap.1 hγ
    refine ⟨hp, hc, frame, J, F₀, F₁, hf, hJ, h₀, h₁, hp, ?_⟩
    intro a ha ha₀ ha₁
    refine (mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg measurableSet_Icc
      (fun t _ ↦ sq_nonneg ‖a t‖))).trans (hgap.2 a ha ha₀ ha₁)
    exact pow_le_pow_left₀ hp.le (min_le_left _ _) 2
  let m := Finset.univ.inf' Finset.univ_nonempty gaps
  have hm : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun b _ ↦ (hreal b).1
  refine ⟨m, hm, fun δ hδ hδm D hH hround ↦ ?_⟩
  have hsmall (b : Bool × Bool) : δ < gaps b :=
    hδm.trans_le (Finset.inf'_le gaps (Finset.mem_univ b))
  let e := prescribedHeightChordEquiv D ε hH hε hπ
  let gap (g : HamiltonianChord D globalTrine globalEquators) := gaps (e.symm g)
  have hbounds (g : HamiltonianChord D globalTrine globalEquators) :
      δ < gap g ∧ gap g ≤ γ := ⟨hsmall (e.symm g), min_le_right _ _⟩
  refine ⟨gap, ?_, ?_⟩
  · intro g
    obtain ⟨b, rfl⟩ := e.surjective g
    have hge : gap (e b) = gaps b := by simp [gap]
    rw [hge]
    obtain ⟨U, _, hpU, hJU⟩ := hround b
    exact ⟨⟨hδ, hsmall b⟩,
      prescribedHeight_endSpectral_of_reference D ε hH b
        (fun t ht w ↦ hJU t ht _ hpU w) (hreal b).2⟩
  · intro input output
    refine ⟨⟨hδ, lt_min (hbounds input).1 (hbounds output).1⟩,
      fun rate hlo hhi u ↦ ?_⟩
    apply hdec D hH hround input output u rate (hδ.trans hlo)
    exact hhi.trans_le ((min_le_left _ _).trans (hbounds input).2)

end JainFirst.Pairwise.TrineAmbient
