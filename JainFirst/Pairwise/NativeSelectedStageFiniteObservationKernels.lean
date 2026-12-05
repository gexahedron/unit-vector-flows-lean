module

public import JainFirst.Pairwise.NativeSelectedStageObservationKernel
public import JainFirst.Analysis.FiniteAveragedStripObservations
import all JainFirst.Analysis.FiniteAveragedStripObservations
import all JainFirst.Unconditional.SelectedSection.Interfaces

/-! Any finite-dimensional linear model embedded in the retained state
has jointly smooth physical observation coordinates across charts. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedTranslation JainFirst.Pairwise.NativeSelectedStageShift
open JainFirst.Pairwise.NativeSelectedStageQuotient

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "ds" => ((1,0) : Point)

local instance finiteKernelObservationsExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finiteKernelObservationsManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Compact literal observations on an original selected section
reconstruct any supplied embedded finite-dimensional subspace, such as
the phase-restricted kernel. The same observations are smooth on all
shifted source sections, not only those that supplied the observations. -/
theorem exists_regionalFiniteObservationReadout
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 ≤ δ)
    (j : X →L[ℝ] StripW1p δ C.planes 4) (hj : Injective j) :
    ∃ (read : StripW1p δ C.planes 4 →L[ℝ] X) (observe : Maps → X)
      (N : Set (StripW1p δ C.planes 4)),
      (∀ k, read (j k) = k) ∧ IsOpen N ∧ (0 : StripW1p δ C.planes 4) ∈ N ∧
      N ⊆ C.chart.region ∧ (∀ b ∈ N, observe (C.chart.map b) = read b) ∧
      ∀ {axes' : D → Vec3} {A' : StripData σ} {stage' : Finset E}
        {i' o' : mixedStageChord G A' stage'} {u' : Strip A' i' o'} {δ' : ℝ}
        (C' : CompletedPhysicalSection G φ axes' u' δ'),
        ContDiffOn ℝ ∞
          (fun q : ℝ × StripW1p δ' C'.planes 4 ↦
            observe (compactStripShift q.1 (C'.chart.map q.2)))
          (univ ×ˢ C'.chart.region) := by
  classical
  let State := StripW1p δ C.planes 4
  let tests (t : InteriorStripObservation Fibre) : X →L[ℝ] ℝ :=
    (t.functional C.tube).comp j
  have hSep (v : (⊤ : Submodule ℝ X)) (hv : v ≠ 0) :
      ∃ t, tests t (v : X) ≠ 0 := by
    have hV : j (v : X) ≠ 0 := by
      intro hz
      apply hv
      exact Subtype.ext (hj (hz.trans (map_zero j).symm))
    obtain ⟨β,hβ,hc,ℓ,hSupp,_,hNorm⟩ := C.tube.exists_normalized_averagedSlice hδ hV
    let t : InteriorStripObservation Fibre := ⟨β,hβ,hc,hSupp,ℓ⟩
    refine ⟨t,?_⟩
    have ht : tests t (v : X) = 1 := hNorm
    rw [ht]
    exact one_ne_zero
  obtain ⟨F,R,hR⟩ := exists_finset_reconstruction_of_separating ⊤ tests hSep
  let L : (F → ℝ) →L[ℝ] X := (⊤ : Submodule ℝ X).subtypeL.comp R
  let read : State →L[ℝ] X := L.comp (ContinuousLinearMap.pi (fun t : F ↦ t.val.functional C.tube))
  have hRead (x : X) : read (j x) = x :=
    congrArg Subtype.val (hR ⟨x,Submodule.mem_top⟩)
  choose K windows hK hOff hWin hWin0 hWinRegion hObs using
    fun t : F ↦ exists_regionalPhysicalObservationKernel G φ C t.val.β t.val.smooth
      t.val.compactSupport t.val.support_subset t.val.covector
  let N : Set State := C.chart.region ∩ ⋂ t : F, windows t
  let observe (m : Maps) : X :=
    L (fun t : F ↦ stripShiftIntegral (K t) ds (ι ∘ stripMap m) 0)
  refine ⟨read,observe,N,hRead,C.tube.region_isOpen.inter
    (isOpen_iInter_of_finite hWin),⟨C.tube.zero_mem_region,mem_iInter.mpr hWin0⟩,
    inter_subset_left,?_,?_⟩
  · intro b hb
    apply congrArg L
    funext t
    exact hObs t b (mem_iInter.mp hb.2 t)
  · intro axes' A' stage' i' o' u' δ' C'
    apply L.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro t
    exact contDiffOn_crossSectionPhysicalMoment G φ C' (K t) (hK t)
      (tsupport t.val.β) t.val.compactSupport (hOff t)

end JainFirst.Pairwise.NativeSelectedStageSmooth

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_regionalFiniteObservationReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_regionalFiniteObservationReadout
