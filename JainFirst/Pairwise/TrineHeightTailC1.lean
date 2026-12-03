module

public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Pairwise.TrineHeightFlowStructure
public import JainFirst.Floer.V4.PairExistence.StripAutonomousTailC1
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
import all JainFirst.Pairwise.TrineHeightStationaryPlanes
import all JainFirst.Pairwise.TrineHeightFlowStructure
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StripEnergyClass

/-!
# Uniform decay charts for the first-sphere height

The transverse pair obtained by reversing the explicit height flow admits
common end charts. Their rates depend only on the height parameter and the
four chord points. The compatible structure need agree with the round
product structure only near those points.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm
local notation "J₀" => triangleProductStructure
set_option quotPrecheck false in
local notation "W" => BoundaryCoordinates (Module.finrank ℝ (trineArcBrane false).modelSpace)
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hω u))

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true

/-- The untwisted equation is round on both closed tails whenever the original
structure is round near the four actual constant height chords. -/
theorem prescribedHeight_round_tail_cr (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hround : ∀ b : Bool × Bool,
      ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
        ∀ t ∈ T, ∀ x ∈ U, ∀ w : TangentSpace I₃ x,
          D.complexStructure.tangentEndomorphism (t, x) w = J₀ x w)
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (out : Bool) :
    ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      mfderivWithin Hₛ I₃ (v u) S (s, t) (0, 1) =
        J₀ ((v u) (s, t)) (mfderivWithin Hₛ I₃ (v u) S (s, t) (1, 0)) := by
  let g : HamiltonianChord D globalTrine globalEquators := if out then output else input
  obtain ⟨b, hb⟩ := (prescribedHeightChord_bijective D ε hH hε hπ).surjective g
  have hg : g.val chordStart = globalArcEndPoint b.1 b.2 :=
    congrArg (fun c : HamiltonianChord D globalTrine globalEquators ↦ c.val chordStart) hb.symm
  obtain ⟨U, hU, hpU, hJU⟩ := hround b
  let N : Set TrineProduct := {x | ∀ t ∈ T, chordFlow D 0 t x ∈ U}
  have hN : IsOpen N := by
    have hF : Continuous (fun p : TrineProduct × ℝ ↦ chordFlow D 0 p.2 p.1) :=
      (chordFlow_contMDiff D ambientForm_nondegenerate).continuous.comp
        ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    have hA := hU.preimage hF
    exact isOpen_iff_mem_nhds.2 fun x hx ↦
      isCompact_Icc.eventually_forall_of_forall_eventually
        fun t ht ↦ hA.mem_nhds (hx t ht)
  have hpN : g.val chordStart ∈ N := by
    intro t _
    rw [hg, prescribedHeight_chordFlow D ε hH, trineInterpolatedFlow_endpoint]
    exact hpU
  have hlim := chordFlowStraightened_tendsto_end hω u out
  have hnear := eventually_prod_principal_iff.mp (hlim.eventually (hN.mem_nhds hpN))
  apply chordFlowStraightened_tail_cr_closed hω u out
  filter_upwards [hnear] with s hs t ht w
  have hxU : chordFlow D 0 t ((v u) (s, t)) ∈ U := hs t ht t ht
  let e := chordFlowTangentTransport D ambientForm_nondegenerate ((v u) (s, t)) t
  change e.symm (D.complexStructure.tangentEndomorphism
    (t, chordFlow D 0 t ((v u) (s, t))) (e w)) = J₀ ((v u) (s, t)) w
  rw [hJU t ht _ hxU]
  have hE (z : TangentSpace I₃ ((v u) (s, t))) :
      e z = mfderiv I₃ I₃ (chordFlow D 0 t) ((v u) (s, t)) z :=
    chordFlowTangentTransport_apply D ambientForm_nondegenerate ((v u) (s, t)) t z
  have hcomm : J₀ (chordFlow D 0 t ((v u) (s, t))) (e w) =
      e (J₀ ((v u) (s, t)) w) := by
    rw [hE, hE]
    exact prescribedHeight_chordFlow_roundStructure D ε hH 0 t ((v u) (s, t)) w
  rw [hcomm, e.symm_apply_apply]

/-- The actual transverse height branes give a chart and a positive rate at
each end, independently of any strip or compatible perturbation. -/
theorem exists_trineHeight_endC1_chart (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (b : Bool × Bool) (out : Bool) :
    ∃ ψ : PartialDiffeomorph I₃ 𝓘(ℝ, W) TrineProduct W ∞,
      globalArcEndPoint b.1 b.2 ∈ ψ.source ∧ ψ (globalArcEndPoint b.1 b.2) = 0 ∧
      ∃ γ > 0, ∀ (u : ℝ × ℝ → TrineProduct), ContMDiffOn Hₛ I₃ 3 u S →
        (∀ᶠ s : ℝ in F out, ∀ t ∈ T, mfderivWithin Hₛ I₃ u S (s, t) (0, 1) =
          J₀ (u (s, t)) (mfderivWithin Hₛ I₃ u S (s, t) (1, 0))) →
        (∀ s, u (s, 0) ∈ globalTrine) →
        (∀ s, u (s, 1) ∈ chordFlow (heightData ε) 0 1 ⁻¹' globalEquators) →
        Tendsto u ((F out) ×ˢ 𝓟 T) (𝓝 (globalArcEndPoint b.1 b.2)) →
        IntegrableOn (stripSymplecticAreaDensity trineProductForm u) S →
        ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0, ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
          u (s, t) ∈ ψ.source ∧ ‖ψ (u (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (-rate * |s|) := by
  let D := heightData ε
  let hH := heightData_hamiltonian ε
  let g := prescribedHeightChord D ε hH b.1 b.2
  let j₀ := (B false).embedding
  let j₁ := chordFlow D 1 0 ∘ (B true).embedding
  have hnd := prescribedHeight_nativeNondegenerate D ε hH hε hπ
  have h₀ : range j₀ = globalTrine := trineArcBrane_support false
  have h₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  have h₁' : range j₁ = chordFlow D 0 1 ⁻¹' globalEquators := by
    rw [chordFlowReverse_range D hω, h₁]
  obtain ⟨a, ha⟩ : g.val chordStart ∈ range j₀ := h₀.symm ▸ g.property.1
  obtain ⟨c, hc⟩ : g.val chordFinish ∈ range (B true).embedding :=
    h₁.symm ▸ g.property.2.1
  have hab : chordFlow D 0 1 (j₀ a) = (B true).embedding c := by
    rw [ha, hc]
    exact chord_eq_flow D ambientForm_nondegenerate g chordFinish
  have hcorner : j₀ a = j₁ c := by
    change j₀ a = chordFlow D 1 0 ((B true).embedding c)
    rw [← hab, chordFlow_trans D ambientForm_nondegenerate, chordFlow_self]
  have hLag := chordFlowReverse_lagrangianEmbedding D hω hnd.2.1 1
  have hCompl := chordFlowReverse_tangent_isCompl D hω hnd a c hab
  have ha' : (B false).embedding a = globalArcEndPoint b.1 b.2 := ha
  cases out
  · obtain ⟨ψ, _, hx, hz, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
      Native.Slice.Block.exists_common_tailC1_chart_atTop hω
        triangleProductStructure_compatible hnd.1 hLag hcorner hCompl
    rw [h₀, h₁'] at hdec
    refine ⟨ψ, ha' ▸ hx, ha' ▸ hz, γ, hγ, fun u hu hcr hlo hup hlim he rate hr hrg ↦ ?_⟩
    obtain ⟨C, hC, hc⟩ := hdec u hu hcr hlo hup (ha'.symm ▸ hlim) he rate hr hrg
    refine ⟨C, hC, ?_⟩
    filter_upwards [hc, eventually_ge_atTop (0 : ℝ)] with s hs hnon t ht
    simpa only [abs_of_nonneg hnon] using hs t ht
  · obtain ⟨ψ, _, hx, hz, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
      Native.Slice.Block.exists_common_tailC1_chart_atBot hω
        triangleProductStructure_compatible hnd.1 hLag hcorner hCompl
    have hcenter : (chordFlow D 1 0 ∘ (B true).embedding) c =
        globalArcEndPoint b.1 b.2 := hcorner.symm.trans ha'
    rw [h₀, h₁'] at hdec
    refine ⟨ψ, hcenter ▸ hx, hcenter ▸ hz, γ, hγ, fun u hu hcr hlo hup hlim he rate hr hrg ↦ ?_⟩
    obtain ⟨C, hC, hc⟩ := hdec u hu hcr hlo hup (hcenter.symm ▸ hlim) he rate hr hrg
    refine ⟨C, hC, ?_⟩
    filter_upwards [hc, eventually_le_atBot (0 : ℝ)] with s hs hnon t ht
    simpa only [abs_of_nonpos hnon, neg_mul_neg] using hs t ht

/-- A fixed end chart works for every actual height strip and every compatible
structure that is round on neighbourhoods of the four chord points. -/
theorem exists_trineHeight_commonEndC1 (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (b : Bool × Bool) (out : Bool) :
    ∃ ψ : PartialDiffeomorph I₃ 𝓘(ℝ, W) TrineProduct W ∞,
      globalArcEndPoint b.1 b.2 ∈ ψ.source ∧ ψ (globalArcEndPoint b.1 b.2) = 0 ∧
      ∃ γ > 0, ∀ (D : StripData trineProductForm),
        (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
        (∀ b : Bool × Bool,
          ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
            ∀ t ∈ T, ∀ x ∈ U, ∀ w : TangentSpace I₃ x,
              D.complexStructure.tangentEndomorphism (t, x) w = J₀ x w) →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output),
          (if out then output else input).val chordStart = globalArcEndPoint b.1 b.2 →
          ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0, ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
            (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ C * Real.exp (-rate * |s|) := by
  obtain ⟨ψ, hx, hz, γ, hγ, hc⟩ := exists_trineHeight_endC1_chart ε hε hπ b out
  refine ⟨ψ, hx, hz, γ, hγ, fun D hH hround input output u hEnd rate hr hrg ↦ ?_⟩
  have hcr := prescribedHeight_round_tail_cr D ε hH hε hπ hround u out
  have hs : ContMDiffOn Hₛ I₃ 3 (v u) S := by
    rw [← closedStrip_eq_stripProduct]
    exact (chordFlowStraightenedStrip hω u).smooth.of_le (by simp)
  let u' := chordFlowStraightenedStrip hω u
  have hlo (s : ℝ) : (v u) (s, 0) ∈ globalTrine := by
    simpa [stripMap, chordParameter] using u'.atLower (stripParameter s)
  have hup (s : ℝ) : (v u) (s, 1) ∈ chordFlow D 0 1 ⁻¹' globalEquators := by
    simpa [stripMap, chordParameter] using u'.atUpper (stripParameter s)
  have hflow : chordFlow D 0 1 = chordFlow (heightData ε) 0 1 := by
    rw [prescribedHeight_chordFlow D ε hH,
      prescribedHeight_chordFlow (heightData ε) ε (heightData_hamiltonian ε)]
  have hup' (s : ℝ) : (v u) (s, 1) ∈ chordFlow (heightData ε) 0 1 ⁻¹' globalEquators := by
    rw [← hflow]
    exact hup s
  have hlim := chordFlowStraightened_tendsto_end hω u out
  rw [hEnd] at hlim
  exact hc (v u) hs hcr hlo hup' hlim (chordFlowStraightened_area_integrable hω u) rate hr hrg

/-- The minimum over the eight labelled ends is positive and is chosen before
the compatible datum, the strip and its decay rate. -/
theorem exists_trineHeight_uniform_C1 (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (b : Bool × Bool) (out : Bool),
      ∃ ψ : PartialDiffeomorph I₃ 𝓘(ℝ, W) TrineProduct W ∞,
        globalArcEndPoint b.1 b.2 ∈ ψ.source ∧ ψ (globalArcEndPoint b.1 b.2) = 0 ∧
        ∀ (D : StripData trineProductForm),
          (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
          (∀ b : Bool × Bool,
            ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
              ∀ t ∈ T, ∀ x ∈ U, ∀ w : TangentSpace I₃ x,
                D.complexStructure.tangentEndomorphism (t, x) w = J₀ x w) →
          ∀ (input output : HamiltonianChord D globalTrine globalEquators)
            (u : Strip D input output),
            (if out then output else input).val chordStart = globalArcEndPoint b.1 b.2 →
            ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0, ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
              (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
                ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ C * Real.exp (-rate * |s|) := by
  classical
  choose ψ hx hz γ hγ hc using exists_trineHeight_commonEndC1 ε hε hπ
  let rates (q : (Bool × Bool) × Bool) := γ q.1 q.2
  refine ⟨Finset.univ.inf' Finset.univ_nonempty rates,
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun q _ ↦ hγ q.1 q.2), ?_⟩
  intro b out
  refine ⟨ψ b out, hx b out, hz b out, fun D hH hround input output u hEnd rate hr hsmall ↦ ?_⟩
  exact hc b out D hH hround input output u hEnd rate hr
    (hsmall.trans_le (Finset.inf'_le rates (Finset.mem_univ (b, out))))

end JainFirst.Pairwise.TrineAmbient
