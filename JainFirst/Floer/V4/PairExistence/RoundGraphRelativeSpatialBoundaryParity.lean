module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialBoundaryIndex
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialChordDeterminants
public import JainFirst.Native.StripAnalysis.StripBoundarySignParity
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree

/-! The actual native graph strip index parity is the difference of the fixed geometric chord degrees. -/

public noncomputable section

open Complex Filter Function Manifold Matrix MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1900
set_option maxHeartbeats 12000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "L" X:max => V2.decoratedLabels G X
local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "tail" d:max => ((ite (d = true) (atTop : Filter ℝ) atBot))
local notation "cap" d:max => (ite (d = true) chordFinish chordStart : ChordInterval)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- For every admissible relative height pair, the same small weight interval
works for the actual completed round-principal strip operator and its chord
parity. All moving planes and frames are those of the original strip. -/
theorem exists_roundGraphRelativePair_uniform_spatialBoundaryParity_of_nonempty [Nonempty D] :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair) (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output),
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ u₀
      ∀ (T : StripProductTransport w)
        (_ : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix)
        (δ : ℝ), 0 ≤ δ → δ < ε →
        let P := roundGraphSpatialPlanes G φ u₀ T
        let J := StripProductTransport.modelStructure (u := w)
        let D' := stripConstantPrincipal J δ P 4
        D'.IsFredholm →
        (D'.index : ZMod 2) =
          roundGraphRelativeChordGeometricDegree G φ X Y (pair X Y) (hH X Y) input -
          roundGraphRelativeChordGeometricDegree G φ X Y (pair X Y) (hH X Y) output := by
  classical
  obtain ⟨ε, hε, hData⟩ := exists_roundGraphRelativePair_uniform_spatialBoundaryIndex G φ
  refine ⟨ε, hε, fun pair hH hRound X Y input output u ↦ ?_⟩
  intro u₀ w T hCert δ hδ hδε P J D' hFred
  obtain ⟨n, e, Q, c, K, A, U₁, W, R, N, κ, hCard, hE, hΩ, hQ, hR, hN, hκ, hAS, hAi, hNear,
      hUS, hUP, hWQ, hTail, hIndex, hParity⟩ :=
    hData pair hH hRound X Y input output u T hCert δ hδ hδε hFred
  have hAT (b d : Bool) : Tendsto (fun s : ℝ ↦ A (s, if b then 1 else 0)) (tail d) (𝓝 1) := by
    have hs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ := (Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul N
    rw [mul_zero] at hρ
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [hρ.eventually (Iio_mem_nhds hr)] with s hs
    rw [dist_eq_norm]
    exact (hNear b s).trans_lt hs
  have hUtail (b d : Bool) : ∀ᶠ s in tail d, U₁ b s = W b d := by
    cases d
    · exact (eventually_le_atBot (-R)).mono fun s hs ↦ hTail b false s hs
    · exact (eventually_ge_atTop R).mono fun s hs ↦ hTail b true s hs
  choose C hCi hCP hC₀ hC₁ using fun b ↦
    exists_compactified_stripUnitaryRealFrame_of_gauge (fun s ↦ (P b s).map e.toLinearMap)
      (fun d ↦ Q d b) (fun s ↦ A (s, if b then 1 else 0))
      (hAS.comp (contDiff_id.prodMk contDiff_const)) (fun s ↦ hAi _) (hAT b)
      (U₁ b) (hUS b) (hUP b) (W b) (hWQ b) (hUtail b)
  have hC (b d : Bool) : C b (cap d) = stripMatrixRealFrame (W b d : Mat (n + 1)) := by
    cases d
    · exact hC₀ b
    · exact hC₁ b
  let a := roundGraphHeightChordOfSameHamiltonian G φ X Y (pair X Y) (hH X Y) input
  let b := roundGraphHeightChordOfSameHamiltonian G φ X Y (pair X Y) (hH X Y) output
  let Δ₁ := roundGraphHeightChordIntersectionDeterminant G φ X Y a
  let Δ₀ := roundGraphHeightChordIntersectionDeterminant G φ X Y b
  have hSigns := roundGraphSpatial_endDeterminant_mul_pos_iff G φ X Y (pair X Y) (hH X Y)
    input output u T hCert hCard e hΩ W C hCi hCP hC
  have hPar : Even D'.index ↔ 0 < Δ₁ * Δ₀ := by
    rw [mul_comm]
    exact hParity.trans hSigns
  have hn₀ : Δ₀ ≠ 0 := roundGraphHeightChordIntersectionDeterminant_ne_zero G φ X Y b
  have hn₁ : Δ₁ ≠ 0 := roundGraphHeightChordIntersectionDeterminant_ne_zero G φ X Y a
  have h := index_parity_eq_orientedIntersectionDegree_sub hn₁ hn₀ hPar
  have hD : Nonempty (Dart E) := inferInstance
  simpa only [roundGraphRelativeChordGeometricDegree, roundGraphHeightChordGeometricDegree,
    dite_eq_left hD] using h

private theorem stripConstantPrincipal_index_of_subsingleton {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F]
    (J : F →L[ℝ] F) (δ : ℝ) (P : Bool → ℝ → Submodule ℝ F) :
    (stripConstantPrincipal J δ P 4).index = 0 := by
  apply ContinuousLinearMap.index_eq_zero_of_bijective
  constructor
  · intro x y _
    apply Subtype.ext
    apply Lp.ext
    exact Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
  · intro y
    refine ⟨0, ?_⟩
    apply Lp.ext
    exact Eventually.of_forall fun _ ↦ Subsingleton.elim _ _

/-- The actual parity formula includes the empty graph model, where both
completed carriers are zero and each chord degree is zero. -/
theorem exists_roundGraphRelativePair_uniform_spatialBoundaryParity :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair) (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output),
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ u₀
      ∀ (T : StripProductTransport w)
        (_ : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix)
        (δ : ℝ), 0 ≤ δ → δ < ε →
        let P := roundGraphSpatialPlanes G φ u₀ T
        let J := StripProductTransport.modelStructure (u := w)
        let D' := stripConstantPrincipal J δ P 4
        D'.IsFredholm →
        (D'.index : ZMod 2) =
          roundGraphRelativeChordGeometricDegree G φ X Y (pair X Y) (hH X Y) input -
          roundGraphRelativeChordGeometricDegree G φ X Y (pair X Y) (hH X Y) output := by
  by_cases h : Nonempty D
  · let : Nonempty D := h
    exact exists_roundGraphRelativePair_uniform_spatialBoundaryParity_of_nonempty G φ
  · let : IsEmpty D := not_nonempty_iff.mp h
    refine ⟨1, one_pos, fun pair hH _ X Y input output u ↦ ?_⟩
    intro u₀ w T hCert δ hδ hδε P J D' hF
    have hI : D'.index = 0 := stripConstantPrincipal_index_of_subsingleton J δ P
    simp only [hI, Int.cast_zero, roundGraphRelativeChordGeometricDegree, roundGraphHeightChordGeometricDegree,
      dite_eq_right h, sub_self]

end JainFirst.Floer.V4

