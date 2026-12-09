module

public import JainFirst.NativeInterface.Coherence
public import JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data

/-! Exact sewing compatibility of the actual selected moving component fields. -/

public noncomputable section

open Bundle Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {q b n m : ℕ}
  (D : Geometry (form := form) L) (C : SewingPatch O q b n m)

local notation "S" => Set.prod C.region (Set.univ : Set M)
local notation "B" => SewingParameters q b × ℂ
local notation "Q" => (fun p : SewingParameters q b ↦ D.polygonData m C.componentLabels (C.componentDomain p))
local notation "Tm" => ModelWithCorners.prod (𝓘(ℝ,B)) I

/-- A selected smooth family agreeing exactly on every positive retained cut
supplies the literal native sewing witness on the same signed patch. -/
theorem sewingCompatible_of_selected_component_fields
    (hRe : ContMDiffOn Tm 𝓘(ℝ) ∞ (fun w : B × M ↦ ((Q) w.1.1).hamiltonianReal w.1.2 w.2) S)
    (hIm : ContMDiffOn Tm 𝓘(ℝ) ∞ (fun w : B × M ↦ ((Q) w.1.1).hamiltonianImag w.1.2 w.2) S)
    (hStruct : ContMDiffOn Tm (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun w : B × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) w.2
        ((((Q) w.1.1).complexStructure w.1.2).toEndomorphism w.2)) S)
    (hThin : C.thin ⊆ C.region)
    (hForm : ∀ p z, (p,z) ∈ C.region → SewingPositive p → ∀ x v,
      (D.polygonData n C.parentLabels (C.parentDomain p)).hamiltonianForm (C.embed p z) x
        (fderivWithin ℝ (C.embed p) (C.componentDomain p).surface z v) = ((Q) p).hamiltonianForm z x v)
    (hJ : ∀ p z, (p,z) ∈ C.region → SewingPositive p →
      (D.polygonData n C.parentLabels (C.parentDomain p)).complexStructure (C.embed p z) =
        ((Q) p).complexStructure z) :
    SewingCompatible D C := by
  have hCoeff (p : SewingParameters q b) (z : ℂ) (hCut : (p,z) ∈ C.region) (hp : SewingPositive p)
      (x : M) (v : ℂ) : sewingPullback D C p z v x = ((Q) p).hamiltonianForm z x v := by
    rw [sewingPullback, oneForm, ← PolygonData.hamiltonianForm_apply]
    exact hForm p z hCut hp x v
  refine ⟨fun w ↦ ((Q) w.1).hamiltonianReal w.2,fun w ↦ ((Q) w.1).hamiltonianImag w.2,
    fun w ↦ ((Q) w.1).complexStructure w.2,hRe,hIm,hStruct,?_,?_,?_⟩
  · intro p z hz hp
    refine ⟨fun x ↦ ⟨?_,?_⟩,(hJ p z hz hp).symm⟩
    · simpa only [PolygonData.hamiltonianForm_apply, Complex.one_re, Complex.one_im, one_mul,
        zero_mul, add_zero] using (hCoeff p z hz hp x 1).symm
    · simpa only [PolygonData.hamiltonianForm_apply, Complex.I_re, Complex.I_im, zero_mul,
        one_mul, zero_add] using (hCoeff p z hz hp x Complex.I).symm
  · exact fun _ _ _ _ ↦ ⟨fun _ ↦ ⟨rfl,rfl⟩,rfl⟩
  · intro p z hz hp
    refine ⟨fun v x ↦ (hCoeff p z (hThin hz) hp x v).trans ?_, hJ p z (hThin hz) hp⟩
    rw [oneForm, PolygonData.hamiltonianForm_apply]

end JainFirst.NativeInterface
