module

public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertFamilyFromBase
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactFreeVisits
public import JainFirst.Pairwise.CobordismFixedBoundaryFreeRegion

/-! A single actual Hilbert family whose active cutoff is visited on an open
neighborhood of a supplied compact strip-map carrier. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 180000

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate)
  (i : M → A) (normalize : A → M)

local notation "Λ" => HilbertParameters
local notation "Time" => ℝ × M
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "End" => E →L[ℝ] E
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x

local notation "Maps" => C(ChordInterval × ChordInterval, M)
local notation "Point" => (ℝ × ℝ)

/-- The given compact map carrier may be enlarged to an open map neighborhood
while retaining one common active cutoff, a finite set of actual source
observations, and exact freezing on the whole frozen space-time set.
The existence of a compact carrier for all required perturbed strips is
not asserted. -/
theorem exists_nativeRelativeHilbertFamily_for_compactMapCarrier
    {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hiClosed : IsClosedEmbedding i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (base : StripData (I := I) (M := M) σ)
    {carrier : Set Maps} (hCarrier : IsCompact carrier)
    {O frozen : Set Time} (hO : IsOpen O) (hProtected : Disjoint O frozen)
    (hVisit : ∀ w ∈ carrier, ∃ z ∈ openStrip, (z.2, stripMap w z) ∈ O) :
    let J := base.complexStructure.freezeSmooth 0
    ∃ (C₀ : ∀ q : Time, EndAt q.2)
      (D : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (S : Set Time) (r : ℝ)
      (family : Λ → StripData σ) (obs : Finset Point) (N : Set Maps),
      (∀ q, (C₀ q).toLinearMap ∈
        (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2)) ∧
      (∀ q : Time, base.complexStructure.tangentEndomorphism q =
        compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C₀ q)) ∧
      IsOpen N ∧ carrier ⊆ N ∧ (∀ z ∈ obs, z ∈ openStrip) ∧
      (∀ w ∈ N, ∃ z ∈ obs, χ (z.2, i (stripMap w z)) = 1) ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ interior (D : Set (ℝ × A)) ∧
      IsCompact S ∧ S ⊆ O ∧ 0 < r ∧
      (∀ a, (family a).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (family a).complexStructure) ∧
      (∀ a (q : Time),
        (fun C : EndAt q.2 ↦
          C.toLinearMap ∈ (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) ∧
          (family a).complexStructure.tangentEndomorphism q =
            compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
          (C₀ q + nativeRelativeHilbertCoefficient σ J i normalize D χ
            ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q)) ∧
      ∀ a q, (a = 0 ∨ q ∉ S ∨ q ∈ frozen) →
        (family a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q := by
  obtain ⟨obs, K, hK, hKO, hObs, hVisits⟩ :=
    JainFirst.Pairwise.cobordismFixedBoundary_compactMapCarrier_finiteFreeVisits hCarrier hO hVisit
  let view (z : Point) (w : Maps) : Time := (z.2, stripMap w z)
  have hc (z : Point) : Continuous (view z) :=
    continuous_const.prodMk (continuous_eval_const (stripParameter z.1, chordParameter z.2))
  let N := ⋃ z ∈ obs, view z ⁻¹' interior K
  have hNOpen : IsOpen N := isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦
    isOpen_interior.preimage (hc z)
  have hNC : carrier ⊆ N := by
    intro w hw
    obtain ⟨z, hz, h⟩ := hVisits w hw
    exact mem_iUnion₂.2 ⟨z, hz, h⟩
  obtain ⟨C₀,hC₀,hBase,D,χ,S,r,family,hχ,hOne,hD,hS,hSO,hr,hHam,hSmooth,hEq,hF⟩ :=
    exists_nativeRelativeHilbertFamily_of_stripData_compactCore σ hσ i normalize
      hU hi hiClosed hN hdom hleft base hK hO hKO
  refine ⟨C₀,D,χ,S,r,family,obs,N,hC₀,hBase,hNOpen,hNC,hObs,?_,hχ,hD,hS,hSO,hr,hHam,hSmooth,hEq,?_⟩
  · intro w hw
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.1 hw
    exact ⟨z,hz,hOne (view z w) (interior_subset h)⟩
  · intro a q hq
    apply hF a q
    rcases hq with hq | hq | hq
    · exact Or.inl hq
    · exact Or.inr hq
    · exact Or.inr (fun hs ↦ Set.disjoint_left.mp hProtected (hSO hs) hq)

end JainFirst.Native.Slice.Block.F3

namespace JainFirst.Pairwise

open Floer

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

local notation "Point" => (ℝ × ℝ)

/-- One actual hit of the active part of the cutoff suffices: for every
nonstationary zero-H strip the very same cutoff is active on an open patch
of regular injective visits. The observed point itself need not be regular. -/
theorem exists_cobordismFixedBoundary_zeroH_regularCutoffVisit
    (u : Strip A input output)
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hu : u.Nonstationary) (χ : ℝ × W → ℝ) (hχ : Continuous χ)
    (hHit : ∃ z ∈ openStrip, χ (z.2, i (stripMap u.map z)) ≠ 0) :
    ∃ G : Set Point, IsOpen G ∧ G.Nonempty ∧
      ∀ z ∈ G, z ∈ openStrip ∧ χ (z.2, i (stripMap u.map z)) ≠ 0 ∧
        mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ((0,1) : Point) ≠ 0 ∧
        (𝓝 (z.2, stripMap u.map z)).comap (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z := by
  let c (q : ℝ × M) := χ (q.1, i q.2)
  let O := {q : ℝ × M | c q ≠ 0}
  have hc : Continuous c := hχ.comp
    (continuous_fst.prodMk (i.contMDiff.continuous.comp continuous_snd))
  have hO : IsOpen O := isOpen_ne_fun hc continuous_const
  exact exists_cobordismFixedBoundary_zeroH_regularVisit u i hZero hu hO hHit

end JainFirst.Pairwise
