module

public import JainFirst.Unconditional.ContinuationCollaredMaslov.NativeSections
public import JainFirst.Unconditional.ContinuationActualIndex.RelativeActualCollaredTraceLoop
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrismClosedDifference
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingClock
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedOrderedEndsRelativeIndex
public import JainFirst.Unconditional.CylindricalAlignedMembers.Construction
public import JainFirst.Unconditional.CylindricalEndData.Boundary.Structures
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison

/-! The exact native phase of an original finite-H collared pair, with
independent necks and unchanged complete endpoint paths. The original fixed
label sections evaluate the literal tapered inverse centres; the paired
prism then identifies their signed difference with the original unflattened
collar. No analytic index or Maslov equation is an input. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis _root_.JainFirst.Pairwise NativeInterface.V2 Native.StripAnalysis GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
open CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalGraph
open _root_.JainFirst.Unconditional.ContinuationData _root_.JainFirst.Unconditional.CylindricalEndData
  _root_.JainFirst.Unconditional.CylindricalAlignedMembers
open _root_.JainFirst.Unconditional.CylindricalEndData.Boundary
open _root_.JainFirst.Unconditional.ContinuationCollaredMaslov

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (RD → ℂ))
local notation "Square" => ChordInterval × ChordInterval
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable (W : NativeCylindricalTestWindow hR) (s : Finset E)

local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile W) LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef Up hUp hR W axes s
local notation "Pheight" => originalHeightData hRef Up hUp axes (∅, false)
local notation "hsmooth" => contDiff_cylindricalTestProfile (NativeCylindricalTestWindow.H W)
  (NativeCylindricalTestWindow.C W + 1)
local notation "jlo" => lowerEmbedding G φ edge Pheight hsmooth
local notation "jhi" => upperEmbedding edge hR s
local notation "Ref" => mixedStageCobordismRelativeReference RD
local notation "Track" f:max T:max => lowerTrack G edge hRef Up hUp W axes f T

/-- The original fixed-label Maslov character has the exact universal raw
phase readout for both actual finite-H centres. The class on the left is
already the original unflattened collared difference. -/
theorem exists_finiteH_nativePhase_of_originalCollaredPair
    {forward : Bool} (T₀ T₁ : ℝ)
    {D₀ D₁ : ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD)}
    {input output : C(ChordInterval,Target)}
    (u₀ : ContinuationStrip D₀ (Track forward T₀) (fun _ ↦ High) input output)
    (u₁ : ContinuationStrip D₁ (Track forward T₁) (fun _ ↦ High) input output)
    (F₀ : CobordismFixedBoundaryAmbientFrame incl (finiteHTaperedCenter W forward T₀ u₀.map))
    (F₁ : CobordismFixedBoundaryAmbientFrame incl (finiteHTaperedCenter W forward T₁ u₁.map))
    {n : ℕ}
    (e₀ e₁ : Fibre ≃L[ℝ] EuclideanSpace ℂ (Fin (n+1)))
    (a b' : EuclideanSpace ℂ (Fin (n+1)) ≃L[ℂ] Raw)
    (r₀ r₁ : Fibre ≃L[ℝ] Raw)
    (hRead₀ : r₀ = e₀.trans (mixedStageCobordismRelativeEndpointRealReadout RD a))
    (hRead₁ : r₁ = e₁.trans (mixedStageCobordismRelativeEndpointRealReadout RD b'))
    (hRound₀ : mixedStageCobordismRelativeRoundReadout RD F₀ r₀)
    (hRound₁ : mixedStageCobordismRelativeRoundReadout RD F₁ r₁)
    (hEnd₀ : ∀ d t, mixedStageCobordismRelativeComplexFrame RD F₀ r₀ hRound₀ (face d,t) =
      mixedStageCobordismRelativeComplexFrame RD F₀ r₀ hRound₀ (face d,mid))
    (hEnd₁ : ∀ d t, mixedStageCobordismRelativeComplexFrame RD F₁ r₁ hRound₁ (face d,t) =
      mixedStageCobordismRelativeComplexFrame RD F₁ r₁ hRound₁ (face d,mid))
    (P₀ P₁ : Bool → ℝ → Submodule ℝ Fibre) :
    let v₀ := finiteHTaperedCenter W forward T₀ u₀.map
    let v₁ := finiteHTaperedCenter W forward T₁ u₁.map
    ∀ (hV₀L : ∀ t, v₀ (t,chordStart) ∈ range jlo)
      (hV₀U : ∀ t, v₀ (t,chordFinish) ∈ range jhi)
      (hV₁L : ∀ t, v₁ (t,chordStart) ∈ range jlo)
      (hV₁U : ∀ t, v₁ (t,chordFinish) ∈ range jhi),
    P₀ = cobordismFixedBoundaryTracePlanes jlo jhi v₀ F₀.frame hV₀L hV₀U →
    P₁ = cobordismFixedBoundaryTracePlanes jlo jhi v₁ F₁.frame hV₁L hV₁U →
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference W (continuous_compactClock forward T₀)
        (continuous_compactClock forward T₁) u₀ u₁ LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by rw [compactClock_chordStart,compactClock_chordStart])
        (by rw [compactClock_chordFinish,compactClock_chordFinish])
    ∃ Γ : Path (1 : Circle) 1,
      (Native).maslov BOrig = Circle.degree Γ ∧
      ∀ (x : ℝ) (A B : Bool → Raw ≃L[ℂ] Raw),
        (∀ j, (Ref).map ((A j).toLinearMap.restrictScalars ℝ) =
          (P₀ j x).map (e₀.trans (measuredReadoutRealEquiv a)).toLinearMap) →
        (∀ j, (Ref).map ((B j).toLinearMap.restrictScalars ℝ) =
          (P₁ j x).map (e₁.trans (measuredReadoutRealEquiv b')).toLinearMap) →
        Γ (stripParameter x) =
          relativeComplexFramePhase (fun j _ ↦ A j) (fun j _ ↦ B j) (stripParameter x) := by
  intro v₀ v₁ hV₀L hV₀U hV₁L hV₁U hP₀ hP₁ BOrig
  have hj₀ : range jlo = Low := by
    rw [lowerEmbedding_range, originalMovedLower_eq_finalLower G hRef Up hUp axes (∅, false)]
    rfl
  have hj₁ : range jhi = High := by
    rw [upperEmbedding_range, upperBrane_support]
  have h₀L (t : ChordInterval) : v₀ (t,chordStart) ∈ Low := hj₀ ▸ hV₀L t
  have h₀U (t : ChordInterval) : v₀ (t,chordFinish) ∈ High := hj₁ ▸ hV₀U t
  have h₁L (t : ChordInterval) : v₁ (t,chordStart) ∈ Low := hj₀ ▸ hV₁L t
  have h₁U (t : ChordInterval) : v₁ (t,chordFinish) ∈ High := hj₁ ▸ hV₁U t
  have hPhysical (d : Bool) (t : ChordInterval) : u₀.map (face d,t) = u₁.map (face d,t) := by
    cases d
    · exact (u₀.atOutput t).trans (u₁.atOutput t).symm
    · exact (u₀.atInput t).trans (u₁.atInput t).symm
  have hFaces (d : Bool) (t : ChordInterval) : v₀ (face d,t) = v₁ (face d,t) :=
    finiteHTaperedCenter_sameEnds W forward T₀ T₁ u₀.map u₁.map hPhysical d t
  have hLoop (U' : Set Target) (hU' : U' = cobordismFixedBoundaryUpper hR (remainingStage edge s))
      (C' : MixedStageCobordismRelativeSections RD (stripLabels Low U'))
      (hj' : range jhi = U')
      (hClo : ∀ y (hy : jlo y ∈ Low), C'.plane false ⟨jlo y,hy⟩ =
        mixedStageCobordismRelativeEmbeddedTangent RD jlo y)
      (hChi : ∀ y (hy : jhi y ∈ U'), C'.plane true ⟨jhi y,hy⟩ =
        mixedStageCobordismRelativeEmbeddedTangent RD jhi y)
      (hu₀ : ∀ t, v₀ (t,chordFinish) ∈ U') (hu₁ : ∀ t, v₁ (t,chordFinish) ∈ U') :
      ∃ Γ : Path (1 : Circle) 1,
        C'.maslov (closedSignedSquareDifference (X := TopCat.of Target) (stripLabels Low U')
          false true v₀ v₁ h₀L hu₀ h₁L hu₁ (hFaces false) (hFaces true)) = Circle.degree Γ ∧
        ∀ (x : ℝ) (A B : Bool → Raw ≃L[ℂ] Raw),
          (∀ j, (Ref).map ((A j).toLinearMap.restrictScalars ℝ) = (P₀ j x).map r₀.toLinearMap) →
          (∀ j, (Ref).map ((B j).toLinearMap.restrictScalars ℝ) = (P₁ j x).map r₁.toLinearMap) →
          Γ (stripParameter x) =
            relativeComplexFramePhase (fun j _ ↦ A j) (fun j _ ↦ B j) (stripParameter x) := by
    subst U'
    obtain ⟨Γ,hDegree,hNative⟩ :=
      exists_originalCollaredFixedLabelRelativeLoop RD jlo jhi hR (W).outgoingProfile LowerFibre
        (remainingStage edge s) hj₀ hj' C' hClo hChi
        v₀ v₁ h₀L hu₀ h₁L hu₁ F₀ F₁ r₀ r₁ hRound₀ hRound₁ hFaces hEnd₀ hEnd₁
    refine ⟨Γ,hDegree,?_⟩
    intro x A B hA hB
    apply hNative x A B
    · intro j
      rw [← hP₀]
      exact hA j
    · intro j
      rw [← hP₁]
      exact hB j
  obtain ⟨Γ,hDegree,hNative⟩ := hLoop High (upperBrane_support edge hR s) Native hj₁
    (originalCollaredNativeSections_lower G φ edge hRef Up hUp hR W axes s)
    (originalCollaredNativeSections_upper G φ edge hRef Up hUp hR W axes s) h₀U h₁U
  obtain ⟨_hKL₀,_hKU₀,_hKL₁,_hKU₁,_hKLeft,_hKRight,hKernel⟩ :=
    finiteH_originalCollaredClosedDifference_eq_tapered W forward LowerFibre High T₀ T₁
      u₀ u₁ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hClass : BOrig =
      closedSignedSquareDifference (X := TopCat.of Target) Labels false true
        v₀ v₁ h₀L h₀U h₁L h₁U (hFaces false) (hFaces true) := hKernel
  refine ⟨Γ,(congrArg ((Native).maslov) hClass).trans hDegree,?_⟩
  intro x A B hA hB
  have hr₀ : e₀.trans (measuredReadoutRealEquiv a) = r₀ := hRead₀.symm
  have hr₁ : e₁.trans (measuredReadoutRealEquiv b') = r₁ := hRead₁.symm
  apply hNative x A B
  · intro j
    exact (hA j).trans (congrArg (fun f : Fibre ≃L[ℝ] Raw ↦ (P₀ j x).map f.toLinearMap) hr₀)
  · intro j
    exact (hB j).trans (congrArg (fun f : Fibre ≃L[ℝ] Raw ↦ (P₁ j x).map f.toLinearMap) hr₁)

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_nativePhase_of_originalCollaredPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteH_nativePhase_of_originalCollaredPair

end JainFirst.Unconditional.ContinuationActualIndexAttachment
