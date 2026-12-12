module

public import JainFirst.Unconditional.FixedContinuationEnergy.Brane
import all JainFirst.LineSectionPairHomotopy
import all JainFirst.RelativeLineWinding

/-! A continuously varying, nonzero boundary section yields one relative
winding, even if its projection moves in the ambient space. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle CategoryTheory

variable {P : TopPair.{0}} {B ι : Type} [TopologicalSpace B]
  (C : VectorBundleCore ℂ B ℂ ι)
  (g : ℝ × P.fst → B) (s : ℝ × P.fst → ℂ)
  (hs : Continuous (fun x ↦ (⟨g x,s x⟩ : C.TotalSpace)))
  (hn : ∀ t (x : P.snd), s (t,P.map x) ≠ 0)

def pathPair (t : ℝ) : P ⟶ thomPair ℂ C.Fiber := by
  let f : C(P.fst, C.TotalSpace) :=
    ⟨fun x ↦ ⟨g (t,x),s (t,x)⟩, hs.comp (continuous_const.prodMk continuous_id)⟩
  have hh (x : P.snd) : f (P.map x) ∈ zeroSectionCompl ℂ C.Fiber :=
    mem_zeroSectionCompl.mpr (hn t x)
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom
    ⟨fun x ↦ ⟨f (P.map x),hh x⟩, (f.continuous.comp P.map.hom.continuous).subtype_mk hh⟩)
    (TopCat.ext fun _ ↦ rfl)

theorem pathPair_winding :
    complexLineSectionWinding (pathPair (P := P) C g s hs hn 0) =
      complexLineSectionWinding (pathPair (P := P) C g s hs hn 1) := by
  let F (p : unitInterval × P.fst) : C.TotalSpace :=
    ⟨g (p.1,p.2),s (p.1,p.2)⟩
  have hF : Continuous F :=
    hs.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hb (p : unitInterval × P.snd) : F (p.1,P.map p.2) ∈ zeroSectionCompl ℂ C.Fiber :=
    mem_zeroSectionCompl.mpr (hn p.1 p.2)
  let H : TopPair.Homotopy (pathPair C g s hs hn 0) (pathPair C g s hs hn 1) := {
    fst := ⟨⟨F,hF⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
    snd := ⟨⟨fun p ↦ ⟨F (p.1,P.map p.2),hb p⟩,
      (hF.comp (continuous_fst.prodMk (P.map.hom.continuous.comp continuous_snd))).subtype_mk _⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩ }
  unfold complexLineSectionWinding
  rw [H.congr_singularHomologyMap (ModuleCat.of ℤ ℤ) 2]

end JainFirst.Unconditional.FixedContinuationEnergy
