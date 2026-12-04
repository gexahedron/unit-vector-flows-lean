module

public import JainFirst.Unconditional.SelectedTranslation.Main

/-!
# Fit of the retained translation vector against its consumers (part E)

Consumers and the object their cited Lean takes:

* `mixed-regularity--selected-shift-derivative`
  (`mixedStageCobordismRelativePhaseWeightedShift_hasDerivAt`,
  Pairwise/MixedStageCobordismRelativePhaseWeightedShiftDerivative.lean:90, and
  `exists_mixedStageCobordismRelativePhaseWeightedShiftOrbit`, …ShiftOrbit.lean:61): a "supplied
  physical weighted orbit" `orbit : StripW1p δ planes 4` with
  `hRaw : orbit.val =ᵐ[ν] stripJet δ (fun z ↦ (F.frame q).symm (mfderiv I (stripMap u.map) z (1, 0)))`,
  `q = (stripParameter z.1, chordParameter z.2)`, for a `CobordismFixedBoundaryAmbientFrame F` of `u`,
  a `CobordismFixedBoundarySpatialSectionData A T δ planes` `C'` with
  `planes = cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁`, end readout jets of `u`
  toward **constant** points `x b` (ShiftDerivative) and in addition `hZero` (zero Hamiltonian) and
  Fredholmness (ShiftOrbit).
* `mixed-regularity--selected-represented-quotient`
  (`exists_mixedStageCobordismRelativePhaseWeightedQuotient`, …Quotient.lean:110): the same `hRaw`,
  `hNe : orbit ≠ 0`, `hn : u.Nonstationary`, `hZero`, readout jets toward constant points for every
  strip of the datum, and the same section data.

What the retained element supplies, compiled below:

* the jet in the consumers' frame convention: the field `centreFrame` of
  `CobordismFixedBoundarySpatialSectionData` (NativeSectionData.lean:69) says that `(F.frame q)` is the
  inverse of the tube frame at the centre state `0`. `selectedOrbit_jet_centreTubeFrame` states the jet
  identity of `selectedOrbit` with the retained tube's `tube_frame z 0`, and
  `selectedOrbit_rawJet_of_centreFrame` gives exactly `hRaw` for every frame family `e` with the
  `centreFrame` relation to the retained tube;
* nonvanishing (`hNe`) at nonstationary strips (`selectedOrbit_ne_zero`, Main).

What does **not** meet (not supplied here, and not assumed): the consumers are stated for a
`CobordismFixedBoundarySpatialSectionData` (a different structure from `CompletedPhysicalSection`,
with the coefficient model `cobordismFixedBoundary_principal (spatialAmbientStructure …)` instead of
the compatible-core model, and trace planes defined from `F.frame`), and their end hypotheses do not
fit the strips of a height stage of `P`: `hZero` fails (the height Hamiltonian), and
`CobordismFixedBoundaryEndReadoutJets … (x b)` toward constant points forces both end chords to be
constant paths, while the proved end jets (`AmbientEndJets`) are toward the parametrized chords. The
missing transport is: (1) the chord-flow straightening `chordFlowStraightenedStrip` of `u` into the
zero-Hamiltonian datum `chordFlowStraightenedData` and the linearized flow acting on the longitudinal
vector; (2) a cobordism ambient frame, compact tube and section data for the straightened strip whose
centre tube is identified with the retained tube `Tᵤ` (frames and trace planes equal to the retained
ones, so that the domains `StripW1p δ planes 4` coincide); (3) for the quotient and the orbit theorem,
readout jets of every strip of the straightened datum (inverse of the straightening; see the record of
`mixed-regularity--selected-actual-weighted-inverse`). Alternatively the consumers' proofs can be
redone on `CompletedPhysicalSection`; they use the orbit only through `hRaw` and `hNe`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedTranslation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (Measure.restrict (volume : Measure (ℝ × ℝ)) Floer.openStrip)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Section

variable {G φ}

/-- On the closed strip the tube frame of the centre state `0` is the fibre frame of the tube at the
fibre point `0` (the frame of the field `centreFrame` of the cobordism section data). -/
theorem sectionTubeFrame_zero_eq {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) {z : Point} (hz : z ∈ Floer.closedStrip) :
    (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre) =
      C.tube.tube_frame z 0 (mem_ball_self C.tube.radius_pos) := by
  classical
  have h := C.tube.frame_eq_tubeFrame (C.tube.core_subset_region C.tube.zero_mem_core) hz
  let E₀ (a : Fibre) : Fibre ≃L[ℝ] Fibre :=
    if ha : a ∈ ball 0 C.tube.radius then C.tube.tube_frame z a ha
    else ContinuousLinearEquiv.refl ℝ Fibre
  have he (a : Fibre) (ha : a ∈ ball 0 C.tube.radius) : E₀ a = C.tube.tube_frame z a ha := by
    simp only [E₀, dite_eq_left ha]
  have hzero : C.tube.value 0 (⟨z, hz⟩ : ClosedStripDomain) = 0 := by simp
  rw [h, ← he _ (C.tube.value_ball (C.tube.core_subset_region C.tube.zero_mem_core) ⟨z, hz⟩),
    hzero, he 0 (mem_ball_self C.tube.radius_pos)]

end Section

/-- The jet identity of the retained element with the retained tube's fibre frame at the fibre
point `0` (the frame convention of the cobordism section data). -/
theorem selectedOrbit_jet_centreTubeFrame {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    ((selectedOrbit G φ P hw hs u).val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun z ↦ ((selectedSection G φ P hw hs u).tube.tube_frame z 0
          (mem_ball_self (selectedSection G φ P hw hs u).tube.radius_pos) : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) :=
  (selectedOrbit_jet G φ P hw hs u).trans (stripJet_ae_eq_of_eqOn δ fun _ hz ↦
    DFunLike.congr_fun (sectionTubeFrame_zero_eq _ (Ioo_subset_Icc_self hz)) _)

/-- **Consumer shape `hRaw`.** For every family of frames `e q : Fibre ≃L[ℝ] Tₓ` along `u` whose
inverse is the retained tube's fibre frame at `0` (exactly the field `centreFrame` of a
`CobordismFixedBoundarySpatialSectionData` built on the retained tube, with `F.frame = e`), the
retained element satisfies the premise `hRaw` of the ShiftDerivative / ShiftOrbit / Quotient
theorems. The relation `he` is part of the missing packaging of the retained tube as cobordism
section data; it is not a property of the retained element. -/
theorem selectedOrbit_rawJet_of_centreFrame {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (e : ∀ q : Square, Fibre ≃L[ℝ] TangentSpace Iₛ (u.map q))
    (he : ∀ (w : Point) (v : Fibre)
      (h0 : (0 : Fibre) ∈ ball 0 (selectedSection G φ P hw hs u).tube.radius),
      (((selectedSection G φ P hw hs u).tube.tube_frame w 0 h0).symm v : Fibre) =
        (e (stripParameter w.1, chordParameter w.2) v : Fibre)) :
    ((selectedOrbit G φ P hw hs u).val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun z ↦ (e (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) := by
  refine (selectedOrbit_jet_centreTubeFrame G φ P hw hs u).trans
    (stripJet_ae_eq_of_eqOn δ fun z _ ↦ ?_)
  let C := selectedSection G φ P hw hs u
  have h0 : (0 : Fibre) ∈ ball 0 C.tube.radius := mem_ball_self C.tube.radius_pos
  let T₀ := C.tube.tube_frame z 0 h0
  let v : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0)
  change (T₀ v : Fibre) = ((e (stripParameter z.1, chordParameter z.2)).symm v : Fibre)
  have hT : (e (stripParameter z.1, chordParameter z.2) (T₀ v) : Fibre) = v := by
    rw [← he z (T₀ v) h0]
    exact T₀.symm_apply_apply v
  exact ((e (stripParameter z.1, chordParameter z.2)).symm_apply_eq.mpr hT.symm).symm

/-- The inputs `hRaw` and `hNe` of the quotient consumer, for a nonstationary strip and a frame
family with the `centreFrame` relation to the retained tube. -/
theorem selectedOrbit_quotientInputs_of_centreFrame {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (hu : u.Nonstationary)
    (e : ∀ q : Square, Fibre ≃L[ℝ] TangentSpace Iₛ (u.map q))
    (he : ∀ (w : Point) (v : Fibre)
      (h0 : (0 : Fibre) ∈ ball 0 (selectedSection G φ P hw hs u).tube.radius),
      (((selectedSection G φ P hw hs u).tube.tube_frame w 0 h0).symm v : Fibre) =
        (e (stripParameter w.1, chordParameter w.2) v : Fibre)) :
    selectedOrbit G φ P hw hs u ≠ 0 ∧
      ((selectedOrbit G φ P hw hs u).val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ (e (stripParameter z.1, chordParameter z.2)).symm
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) :=
  ⟨selectedOrbit_ne_zero G φ P hw hs u hu, selectedOrbit_rawJet_of_centreFrame G φ P hw hs u e he⟩

end JainFirst.Unconditional.SelectedTranslation
