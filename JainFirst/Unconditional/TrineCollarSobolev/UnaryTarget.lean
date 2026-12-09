module

public import JainFirst.Unconditional.TrineCollarSobolev.ClosedFrame
public import JainFirst.Unconditional.TrineCollarSobolev.PacketRank
public import JainFirst.Unconditional.TrineCollarSobolev.Displacement
public import JainFirst.Unconditional.TrineCollarSobolev.FrameNorm
public import JainFirst.Floer.UnaryFilledPolygonOfStrip
public import JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.Floer.UnaryStripPerturbations

/-! Target Sobolev geometry in the original unary coordinates of the
retained coherent local-S collar. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.UnaryStrip JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

local notation "Point" => ℝ × ℝ
local notation "S" => Floer.closedStrip
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "time" j => (if j then (1 : ℝ) else 0)
local notation "Planes" => JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)
  (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) (d : PolygonDomain 1)

local notation "Z" => C.regionalZero b ℓ h

/-- This is the original physical corrected map in the full unary chart. -/
def trineOriginalUnaryMap : ℂ → TrineProduct :=
  stripMap (Z).physicalMap ∘ unaryStripCoordinate d

/-- The actual frame is transported pointwise from the original packet at the
actual correction, not replaced by an arbitrary target trivialization. -/
def trineOriginalUnaryFrame : BundleFrame (I := I₃) (trineOriginalUnaryMap C b ℓ h d) :=
  fun z ↦ (Z).tube_data.tube.frame (Z).correction (unaryStripCoordinate d z)

/-- Unary side 0 is the upper edge; unary side 1 is the lower edge. -/
def trineOriginalUnaryPlanes (j : Fin 2) (z : ℂ) : Submodule ℝ Fibre :=
  Planes A b ℓ (decide (j = 0)) (unaryStripCoordinate d z).1

def trineOriginalUnaryBranes (j : Fin 2) : BraneData I₃ TrineProduct :=
  trineArcBrane (decide (j = 0))

/-- Original completed correction values in the same unary coordinates. -/
def trineOriginalUnaryDisplacement : ℂ → Fibre :=
  ((Z).tube_data.tube.fullBoundedValue (Z).correction : Point → Fibre) ∘ unaryStripCoordinate d

/-- Its smoothness includes both real brane edges and both splice joins. -/
theorem trineOriginalUnaryDisplacement_smooth (hδ₀ : 0 < δ) :
    ContDiffOn ℝ ∞ (trineOriginalUnaryDisplacement C b ℓ h d) d.surface :=
  (trine_retained_member_original_jet C hδ₀ b ℓ h).1.comp
    (fun _ hz ↦ (unaryStripCoordinate_contDiffAt d hz).contDiffWithinAt)
    (fun _ hz ↦ unaryStripCoordinate_mem d hz)

/-- Pushing this exact polygon displacement back along the actual chart
is the original correction's closed-strip value at every point. -/
theorem trineOriginalUnaryDisplacement_pullback :
    EqOn (trineOriginalUnaryDisplacement C b ℓ h d ∘ unaryFullStripChart d)
      ((Z).tube_data.tube.fullBoundedValue (Z).correction : Point → Fibre) S := by
  intro p hp
  simp only [trineOriginalUnaryDisplacement,Function.comp_apply,unaryStripCoordinate_chart d hp]

/-- Every unary boundary tangent is read by the original member plane at the
same source time, with the actual marked upper/lower side order. -/
theorem trineOriginalUnaryFrame_boundary :
    BoundaryFrameRealization (d := d) trineOriginalUnaryBranes
      (trineOriginalUnaryMap C b ℓ h d) (trineOriginalUnaryFrame C b ℓ h d)
      (trineOriginalUnaryPlanes (A := A) b ℓ d) := by
  intro j z hz v
  let p := unaryStripCoordinate d z
  have ht : p.2 = time (decide (j = 0)) := by
    fin_cases j
    · change unaryTime d z = 1
      exact unaryTime_onSide_zero d hz
    · change unaryTime d z = 0
      exact unaryTime_onSide_one d hz
  let k : Fibre := v
  let P (q : Point) := ((Z).tube_data.tube.frame (Z).correction q : Fibre ≃L[ℝ] Fibre) k ∈
      Planes A b ℓ (decide (j = 0)) q.1 ↔
    (trineOriginalUnaryBranes j).TangentAt (stripMap (Z).physicalMap q) (show Fibre from k)
  change P p
  rw [show p = (p.1,time (decide (j = 0))) from Prod.ext rfl ht]
  exact trine_original_member_frame_trace C b ℓ h (decide (j = 0)) p.1 k

/-- With the actual unary source measure and weight, the retained target frame
fills every target clause of Sobolev realization on the same native polygon. -/
theorem trineOriginalUnarySobolevRealization (data : SobolevData) {gap : ℝ}
    (hGap : AdmissibleWeight δ gap) (hData : data.Valid d)
    (hCyl : CylindricalOnEnds (polygonData D d) data δ) :
    SobolevRealization (polygonData D d) data δ gap 4 trineOriginalUnaryBranes
      (trineOriginalUnaryMap C b ℓ h d) (trineOriginalUnaryFrame C b ℓ h d)
      (trineOriginalUnaryPlanes (A := A) b ℓ d) := by
  have hU : ContDiffOn ℝ ∞ (unaryStripCoordinate d) d.surface :=
    fun _ hz ↦ (unaryStripCoordinate_contDiffAt d hz).contDiffWithinAt
  have hUS : MapsTo (unaryStripCoordinate d) d.surface S :=
    fun _ hz ↦ unaryStripCoordinate_mem d hz
  refine ⟨⟨by norm_num,by simp⟩,hGap,hData,hCyl,trineOriginalUnaryFrame_boundary C b ℓ h d,?_,?_,?_⟩
  · exact ((Z).smooth hGap.1).comp hU.contMDiffOn hUS
  · have hExact : ∃ K : ℝ, 0 < K ∧ ∀ (q : Point), q ∈ S →
        ∀ k : TangentSpace I₃ (stripMap (Z).physicalMap q),
          ‖((Z).tube_data.tube.frame (Z).correction q) k‖ ≤
            K * ‖tangentSpaceCastModel I₃ (stripMap (Z).physicalMap q) k‖ ∧
          ‖tangentSpaceCastModel I₃ (stripMap (Z).physicalMap q) k‖ ≤
            K * ‖((Z).tube_data.tube.frame (Z).correction q) k‖ :=
      trine_retained_member_original_frame_norm C b ℓ h
    obtain ⟨K,hK,hBounds⟩ := hExact
    refine ⟨K,hK,?_⟩
    intro z hz v
    let p := unaryStripCoordinate d z
    let f : Fibre ≃L[ℝ] Fibre := (Z).tube_data.tube.frame (Z).correction p
    have hB := hBounds p (hUS hz) (show TangentSpace I₃ (stripMap (Z).physicalMap p) from v)
    change ‖f v‖ ≤ K * ‖(show Fibre from v)‖ ∧
      ‖(show Fibre from v)‖ ≤ K * ‖f v‖ at hB ⊢
    exact hB
  · intro ξ hξ
    let η := ξ ∘ unaryFullStripChart d
    have hη : ContDiffOn ℝ ∞ η S :=
      hξ.comp (unaryFullStripChart_contDiffOn d) (unaryFullStripChart_bijOn d).mapsTo
    have hZ := (trine_retained_member_original_jet C hGap.1 b ℓ h).1
    have hc := spatial_original_inverse_frame_smooth (Z).tube_data.tube (Z).correction_region hZ η hη
    apply (hc.comp hU.contMDiffOn hUS).congr
    intro z hz
    change Bundle.TotalSpace.mk' Fibre (trineOriginalUnaryMap C b ℓ h d z)
        ((trineOriginalUnaryFrame C b ℓ h d z).symm (ξ z)) =
      Bundle.TotalSpace.mk' Fibre (trineOriginalUnaryMap C b ℓ h d z)
        ((trineOriginalUnaryFrame C b ℓ h d z).symm (ξ (unaryFullStripChart d (unaryStripCoordinate d z))))
    rw [unaryStripChart_coordinate d hz]

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trineOriginalUnarySobolevRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trineOriginalUnarySobolevRealization
