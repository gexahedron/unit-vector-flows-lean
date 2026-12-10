module

public import JainFirst.Unconditional.ContinuationIdentityFace.NativeWeight
public import JainFirst.Unconditional.ContinuationIdentityFace.Stationary
public import JainFirst.Unconditional.ContinuationIdentityFace.RetainedComparison

/-!
# The full native zero-neck fibre

The ordinary reading of a relative zero-neck solution has an exact inverse.
Both directions keep the same map, complete chord paths, selected families
and relative parameter. This gives native stationary existence and
uniqueness. Intermediate count lemmas isolate an explicit index bridge;
the final theorems discharge it for every originally supplied native
packet using exact operator conjugacy and the actual transverse test
profiles. They do not choose an analytic section or a replacement index.
The final exports specialize this result to the already installed
`select_retainedStageSection`, with its original retained windows and
spectral witnesses, so no supplied packet hypothesis remains there.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationIdentityFace

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Pairwise.CylindricalGraphFredholm
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Selection
open JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Unconditional.CylindricalRegularity.Aligned
open JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
open JainFirst.Unconditional.CylindricalAutonomousContinuationWeights
open JainFirst.Unconditional.RelativeIdentityRegularity
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

private local instance nativeCountStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ
      ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
        (index → EuclideanSpace ℝ (Fin 2)))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance nativeCountStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ
      ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
        (index → EuclideanSpace ℝ (Fin 2)))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) ×
      (ℝ × (HilbertParameters × HilbertParameters))) := Prod.normedSpace

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "Λ" => HilbertParameters
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : Λ) (c : Λ × Λ)

local notation "Chords" => HamiltonianChord Datum
  (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
  (upperBrane edge hR s).support
local notation "Native[" x "," y "]" => ContinuationStrip
  (translatedData Kplus.family Kminus.family bplus bminus 0 c)
  (lowerTrack G edge hRef Up hUp WB a forward 0)
  (fun _ ↦ (upperBrane edge hR s).support) (x).val (y).val
local notation "ordinary[" u "]" =>
  zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u

variable {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}

/-- Read an ordinary strip back in the literal original relative datum
and moving tracks at zero neck. Only proofs of equal presentations change. -/
def zeroNeckNativeStrip
    (v : Strip Datum (zeroNeckChord hQ W s p b input) (zeroNeckChord hQ W s p b output)) :
    Native[input,output] where
  map := v.map
  atOutput := v.atOutput
  atInput := v.atInput
  atLower t := by
    have hp : profile WB forward 0 t = profile WB forward 0 chordStart := by
      simp only [profile, compactClock_zero]
    simpa only [lowerTrack, hp] using v.atLower t
  atUpper t := by
    simpa only [upperBrane_support] using v.atUpper t
  smooth := v.smooth
  equation z hz := by
    change continuationNativeResidual
      (translatedData Kplus.family Kminus.family bplus bminus 0 c) v.map z = 0
    rw [translatedData_zero, identity_residual]
    exact v.equation z hz
  finiteEnergy := by
    simpa only [translatedData_zero, Strip.toContinuation_map] using v.toContinuation.finiteEnergy

/-- The native-to-ordinary round trip is exact on the full solution. -/
theorem zeroNeckNativeStrip_ordinaryStrip (u : Native[input,output]) :
    zeroNeckNativeStrip hQ W s p b Kplus Kminus bplus bminus c ordinary[u] = u := by
  cases u
  rfl

/-- The ordinary-to-native round trip is exact on the full solution. -/
theorem zeroNeckOrdinaryStrip_nativeStrip
    (v : Strip Datum (zeroNeckChord hQ W s p b input) (zeroNeckChord hQ W s p b output)) :
    ordinary[zeroNeckNativeStrip hQ W s p b Kplus Kminus bplus bminus c v] = v := by
  cases v
  rfl

/-- An equivalence of the entire native zero-neck fibre, including every
stationary solution and the same complete ordered endpoint paths. -/
def zeroNeckStripEquiv : Native[input,output] ≃
    Strip Datum (zeroNeckChord hQ W s p b input) (zeroNeckChord hQ W s p b output) where
  toFun := zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c
  invFun := zeroNeckNativeStrip hQ W s p b Kplus Kminus bplus bminus c
  left_inv := zeroNeckNativeStrip_ordinaryStrip hQ W s p b Kplus Kminus bplus bminus c
  right_inv := zeroNeckOrdinaryStrip_nativeStrip hQ W s p b Kplus Kminus bplus bminus c

/-- The original full chord gives an actual native relative zero-neck
solution without selecting a new datum or a new coefficient view. -/
def zeroNeckNativeStationary (x : Chords) : Native[x,x] :=
  zeroNeckNativeStrip hQ W s p b Kplus Kminus bplus bminus c
    (chordStationaryStrip Datum (zeroNeckChord hQ W s p b x))

/-- The stationary native square is the complete original chord at every
longitudinal point, including both compactified ends. -/
theorem zeroNeckNativeStationary_map (x : Chords) (z : ChordInterval × ChordInterval) :
    (zeroNeckNativeStationary hQ W s p b Kplus Kminus bplus bminus c x).map z = x.val z.2 := rfl

/-- Its ordinary reading is stationary in the original physical sense. -/
theorem zeroNeckNativeStationary_stationary (x : Chords) :
    ¬ ordinary[zeroNeckNativeStationary hQ W s p b Kplus Kminus bplus bminus c x].Nonstationary := by
  rw [zeroNeckNativeStationary, zeroNeckOrdinaryStrip_nativeStrip]
  rintro ⟨s₀, s₁, t, hne⟩
  apply hne
  rfl

/-- Stationarity forces equality of the complete original chords,
before and after the harmless equality of the boundary presentations. -/
theorem zeroNeckStationary_endpoints (u : Native[input,output])
    (hu : ¬ ordinary[u].Nonstationary) : input = output := by
  have h := SplitProduct.stationaryStrip_endpoints Datum ordinary[u]
    (stationaryStrip_of_not_nonstationary Datum ordinary[u] hu)
  apply Subtype.ext
  have hPath := congrArg Subtype.val h.symm
  simpa only [zeroNeckChord] using hPath

/-- Every stationary native solution with the same original full paths
is equal as a continuation solution, including all its native fields. -/
theorem zeroNeckStationary_unique (u v : Native[input,output])
    (hu : ¬ ordinary[u].Nonstationary) (hv : ¬ ordinary[v].Nonstationary) : u = v := by
  apply (zeroNeckStripEquiv hQ W s p b Kplus Kminus bplus bminus c).injective
  exact SplitProduct.stationaryStrip_unique Datum ordinary[u] ordinary[v]
    (stationaryStrip_of_not_nonstationary Datum ordinary[u] hu)
    (stationaryStrip_of_not_nonstationary Datum ordinary[v] hv)

/-- The literal starting profile is one of the two original transverse
test graphs. This discharges stationary index zero at the same section
selection, including the incoming empty stage, with no energy-law premise. -/
theorem nativeStarting_stationary_levelIndex_zero
    (hIncoming : forward = false → edge ∉ s) {r η : ℝ}
    (selection : RetainedMemberSelection hQ W
      (profile_smooth WB forward 0 chordStart) p s b r η)
    (u : Native[input,output]) (hu : ¬ ordinary[u].Nonstationary) :
    CrossBlock.levelIndex RD
      (lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (profile_smooth WB forward 0 chordStart))
      (upperEmbedding_range edge hR s) selection ordinary[u] = 0 := by
  apply retainedData_stationary_levelIndex_zero_of_profile hQ W s p b
    (profile_smooth WB forward 0 chordStart) ?_ selection ordinary[u] hu
  let ambientModel := (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel RD))
  let transverse (q : {f : ℝ → ℝ // ContDiff ℝ ∞ f}) : Prop :=
    ∀ (x : ℝ × (V → TrineLevel))
      (y : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)),
      lowerEmbedding G φ edge P₀ q.property x = upperEmbedding edge hR s y →
      IsCompl (mfderiv (𝓘(ℝ).prod (nativeVertexModel V)) ambientModel
        (lowerEmbedding G φ edge P₀ q.property) x).range
        (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) ambientModel
          (upperEmbedding edge hR s) y).range
  change transverse ⟨profile WB forward 0 chordStart, profile_smooth WB forward 0 chordStart⟩
  cases forward
  · have hp : profile WB false 0 chordStart =
        cylindricalTestProfile (WB).H (-(WB).C - 2) := by
      funext t
      simp [profile, compactClock_zero, PlanarGraphContinuation.height,
        NativeCylindricalTestWindow.incomingProfile, cylindricalTestIncomingProfile]
    have hProfile :
        (⟨profile WB false 0 chordStart, profile_smooth WB false 0 chordStart⟩ :
          {f : ℝ → ℝ // ContDiff ℝ ∞ f}) =
        ⟨cylindricalTestProfile (WB).H (-(WB).C - 2),
          contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)⟩ := Subtype.ext hp
    rw [hProfile]
    exact fun x y hxy ↦ retained_incoming_tangent_isCompl
      G φ edge hR WB hRef Up hUp a (retained_seed_endpoints hQ) s (hIncoming rfl) x y hxy
  · have hp : profile WB true 0 chordStart =
        cylindricalTestProfile (WB).H ((WB).C + 1) := by
      funext t
      simp [profile, compactClock_zero, PlanarGraphContinuation.height,
        NativeCylindricalTestWindow.outgoingProfile, cylindricalTestOutgoingProfile]
    have hProfile :
        (⟨profile WB true 0 chordStart, profile_smooth WB true 0 chordStart⟩ :
          {f : ℝ → ℝ // ContDiff ℝ ∞ f}) =
        ⟨cylindricalTestProfile (WB).H ((WB).C + 1),
          contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)⟩ := Subtype.ext hp
    rw [hProfile]
    exact fun x y hxy ↦ retained_outgoing_tangent_isCompl
      G φ edge hR WB hRef Up hUp a (retained_seed_endpoints hQ) s x y hxy

/-- The actual derivative of every originally supplied native packet has
index zero precisely on stationary solutions. All physical data and that
packet are unchanged; the comparison and stationary index are proved. -/
theorem retainedNativeSection_index_zero_iff_stationary
    (u : Native[input,output]) {r η δ : ℝ}
    (selection : RetainedMemberSelection hQ W
      (profile_smooth WB forward 0 chordStart) p s b r η)
    (hReg : RetainedProfileRegular hQ W (profile_smooth WB forward 0 chordStart)
      p s b selection δ)
    (P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus (0,c) u δ)
    (hIncoming : forward = false → edge ∉ s) :
    P.stateDerivative.index = 0 ↔ ¬ ordinary[u].Nonstationary := by
  constructor
  · exact retainedNativeSection_not_nonstationary_of_index_zero
      hQ W s p b Kplus Kminus bplus bminus c u selection hReg P
  · intro hu
    exact (retainedNativeSection_fredholm_index
      hQ W s p b Kplus Kminus bplus bminus c u selection hReg P).2.trans
        (nativeStarting_stationary_levelIndex_zero hQ W s p b
          Kplus Kminus bplus bminus c hIncoming selection u hu)

/-- For a supplied actual index bridge, the whole native index-zero fibre
is a subsingleton. No chosen list of solutions is substituted for it. -/
theorem nativeIndexZero_fibre_subsingleton
    (index : Native[input,output] → ℤ)
    (hIndex : ∀ u, index u = 0 → ¬ ordinary[u].Nonstationary) :
    Subsingleton {u : Native[input,output] // index u = 0} := by
  refine ⟨fun u v ↦ Subtype.ext ?_⟩
  exact zeroNeckStationary_unique hQ W s p b Kplus Kminus bplus bminus c
    u.val v.val (hIndex u.val u.property) (hIndex v.val v.property)

/-- Distinct complete original chords have no native index-zero solution
once the actual index bridge is supplied. -/
theorem nativeIndexZero_fibre_isEmpty_of_ne
    (index : Native[input,output] → ℤ)
    (hIndex : ∀ u, index u = 0 → ¬ ordinary[u].Nonstationary)
    (hne : input ≠ output) : IsEmpty {u : Native[input,output] // index u = 0} := by
  refine ⟨fun u ↦ hne ?_⟩
  exact zeroNeckStationary_endpoints hQ W s p b Kplus Kminus bplus bminus c
    u.val (hIndex u.val u.property)

/-- For equal original chords the entire native index-zero fibre has
exactly the stationary solution, with the original installed weight one.
The single index bridge must be proved for the original supplied operator
on every native solution; it is not selected in this theorem. -/
theorem nativeIndexZero_existsUnique_with_weight
    {K : Type} [Field K] (f : E → Kˣ) (x : Chords)
    (index : Native[x,x] → ℤ)
    (hIndex : ∀ u, index u = 0 ↔ ¬ ordinary[u].Nonstationary) :
    ∃ u : Native[x,x], index u = 0 ∧
      (∀ v : Native[x,x], index v = 0 → v = u) ∧
      (∀ z : ChordInterval × ChordInterval, u.map z = x.val z.2) ∧
      installedContinuationWeight G φ edge hRef Up hUp hR s a f
        (relativeStripCoefficientView G edge hRef Up hUp hR WB s a forward 0 u) = 1 := by
  let u := zeroNeckNativeStationary hQ W s p b Kplus Kminus bplus bminus c x
  have hu : ¬ ordinary[u].Nonstationary :=
    zeroNeckNativeStationary_stationary hQ W s p b Kplus Kminus bplus bminus c x
  refine ⟨u, (hIndex u).2 hu, ?_, ?_, ?_⟩
  · intro v hv
    exact zeroNeckStationary_unique hQ W s p b Kplus Kminus bplus bminus c
      v u ((hIndex v).1 hv) hu
  · exact zeroNeckNativeStationary_map hQ W s p b Kplus Kminus bplus bminus c x
  · exact nativeZero_stationary_installedWeight_eq_one hQ W s p b
      Kplus Kminus bplus bminus c u f hu

/-- The entire original native index-zero fibre is a subsingleton for
any already supplied family of original joint-section packets. -/
theorem retainedNativeIndexZero_fibre_subsingleton {r η δ : ℝ}
    (selection : RetainedMemberSelection hQ W
      (profile_smooth WB forward 0 chordStart) p s b r η)
    (hReg : RetainedProfileRegular hQ W (profile_smooth WB forward 0 chordStart)
      p s b selection δ)
    (P : ∀ u : Native[input,output],
      NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus (0,c) u δ) :
    Subsingleton {u : Native[input,output] // (P u).stateDerivative.index = 0} := by
  apply nativeIndexZero_fibre_subsingleton hQ W s p b Kplus Kminus bplus bminus c
    (fun u ↦ (P u).stateDerivative.index)
  intro u hIndex
  exact retainedNativeSection_not_nonstationary_of_index_zero
    hQ W s p b Kplus Kminus bplus bminus c u selection hReg (P u) hIndex

/-- Distinct complete original chords have empty index-zero fibre for
the originally supplied native section family, at the same weight. -/
theorem retainedNativeIndexZero_fibre_isEmpty_of_ne {r η δ : ℝ}
    (selection : RetainedMemberSelection hQ W
      (profile_smooth WB forward 0 chordStart) p s b r η)
    (hReg : RetainedProfileRegular hQ W (profile_smooth WB forward 0 chordStart)
      p s b selection δ)
    (P : ∀ u : Native[input,output],
      NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus (0,c) u δ)
    (hne : input ≠ output) :
    IsEmpty {u : Native[input,output] // (P u).stateDerivative.index = 0} := by
  apply nativeIndexZero_fibre_isEmpty_of_ne hQ W s p b Kplus Kminus bplus bminus c
    (fun u ↦ (P u).stateDerivative.index) ?_ hne
  intro u hIndex
  exact retainedNativeSection_not_nonstationary_of_index_zero
    hQ W s p b Kplus Kminus bplus bminus c u selection hReg (P u) hIndex

/-- The full original native index-zero count on an equal pair is the
single stationary strip with coefficient one. This works for every
already supplied packet family, including the original weak selector;
no analytic chart or original coefficient is reselected. -/
theorem retainedNativeIndexZero_existsUnique_with_weight
    {K : Type} [Field K] (f : E → Kˣ) (x : Chords) {r η δ : ℝ}
    (selection : RetainedMemberSelection hQ W
      (profile_smooth WB forward 0 chordStart) p s b r η)
    (hReg : RetainedProfileRegular hQ W (profile_smooth WB forward 0 chordStart)
      p s b selection δ)
    (P : ∀ u : Native[x,x],
      NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus (0,c) u δ)
    (hIncoming : forward = false → edge ∉ s) :
    ∃ u : Native[x,x], (P u).stateDerivative.index = 0 ∧
      (∀ v : Native[x,x], (P v).stateDerivative.index = 0 → v = u) ∧
      (∀ z : ChordInterval × ChordInterval, u.map z = x.val z.2) ∧
      installedContinuationWeight G φ edge hRef Up hUp hR s a f
        (relativeStripCoefficientView G edge hRef Up hUp hR WB s a forward 0 u) = 1 := by
  apply nativeIndexZero_existsUnique_with_weight hQ W s p b Kplus Kminus
    bplus bminus c f x (fun u ↦ (P u).stateDerivative.index)
  intro u
  exact retainedNativeSection_index_zero_iff_stationary hQ W s p b
    Kplus Kminus bplus bminus c u selection hReg (P u) hIncoming

section OriginalSelector

variable {δ : ℝ} (S : RetainedSelectionWindows hQ W p δ)
  (hStage : SelectedStageParameterRegular hQ W S s b)
  (hIncoming : forward = false → edge ∉ s) (hδ : 0 ≤ δ)
  (outgoing : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
  (incoming : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)

local notation "chosen[" u "]" => select_retainedStageSection hQ W s p b Kplus Kminus
  bplus bminus (0,c) u S hStage hIncoming hδ outgoing incoming

/-- The derivative of the existing retained selector has index zero
exactly on stationary native solutions. The proof uses the original
S.outSelect or S.inSelect through the existing profile transport. -/
theorem selectedNativeIdentity_index_zero_iff_stationary (u : Native[input,output]) :
    chosen[u].stateDerivative.index = 0 ↔ ¬ ordinary[u].Nonstationary := by
  obtain ⟨r, η, selection, hReg⟩ :=
    exists_startingProfileRegular hQ W s p b S hStage hIncoming
  exact retainedNativeSection_index_zero_iff_stationary hQ W s p b
    Kplus Kminus bplus bminus c u selection hReg chosen[u] hIncoming

/-- The complete native index-zero fibre for the original installed
selector is a subsingleton at its original weight and relative parameter. -/
theorem selectedNativeIdentity_fibre_subsingleton :
    Subsingleton {u : Native[input,output] // chosen[u].stateDerivative.index = 0} := by
  apply nativeIndexZero_fibre_subsingleton hQ W s p b Kplus Kminus bplus bminus c
    (fun u ↦ chosen[u].stateDerivative.index)
  intro u hIndex
  exact (selectedNativeIdentity_index_zero_iff_stationary hQ W s p b
    Kplus Kminus bplus bminus c S hStage hIncoming hδ outgoing incoming u).1 hIndex

/-- Distinct complete original chords have no index-zero solution for
the existing retained joint-section selector itself. -/
theorem selectedNativeIdentity_fibre_isEmpty_of_ne (hne : input ≠ output) :
    IsEmpty {u : Native[input,output] // chosen[u].stateDerivative.index = 0} := by
  apply nativeIndexZero_fibre_isEmpty_of_ne hQ W s p b Kplus Kminus bplus bminus c
    (fun u ↦ chosen[u].stateDerivative.index) ?_ hne
  intro u hIndex
  exact (selectedNativeIdentity_index_zero_iff_stationary hQ W s p b
    Kplus Kminus bplus bminus c S hStage hIncoming hδ outgoing incoming u).1 hIndex

/-- The installed original selector counts precisely the stationary
strip for every equal pair of full chords, with its exact original
relative continuation character equal to one. No packet, frame,
normalization, weight or endpoint is reselected. -/
theorem selectedNativeIdentity_existsUnique_with_weight
    {K : Type} [Field K] (f : E → Kˣ) (x : Chords) :
    ∃ u : Native[x,x], chosen[u].stateDerivative.index = 0 ∧
      (∀ v : Native[x,x], chosen[v].stateDerivative.index = 0 → v = u) ∧
      (∀ z : ChordInterval × ChordInterval, u.map z = x.val z.2) ∧
      installedContinuationWeight G φ edge hRef Up hUp hR s a f
        (relativeStripCoefficientView G edge hRef Up hUp hR WB s a forward 0 u) = 1 := by
  apply nativeIndexZero_existsUnique_with_weight hQ W s p b Kplus Kminus
    bplus bminus c f x (fun u ↦ chosen[u].stateDerivative.index)
  intro u
  exact selectedNativeIdentity_index_zero_iff_stationary hQ W s p b
    Kplus Kminus bplus bminus c S hStage hIncoming hδ outgoing incoming u

end OriginalSelector

end JainFirst.Unconditional.ContinuationIdentityFace
