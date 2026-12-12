module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.SelectedSection.ConsumerFit
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.NativeBaseStageRegularProduct
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians

/-!
# The ordinary torus input to the compact identity face

All nonempty stages use the selected section of the original member.
The empty stage uses the product of the protected trine data at that same δ.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Pairwise Pairwise.NativeBaseStage
  OrdinaryStage SelectedWeight SelectedSection StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- State regularity for every actual ordinary strip of the selected
stage family, including stationary strips and the protected stage. -/
theorem selected_torus_regular {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (P : OrdinaryStageFamily G φ a F aL) (hw : StageWeight G φ P δ)
    (hReg : AllStripsRegular G φ P hw) (s : Finset E)
    {i o : mixedStageChord G (P.data s) s} (v : Strip (P.data s) i o) :
    ActualStripStateRegular (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane s) δ v := by
  by_cases hs : s = ∅
  · subst s
    obtain ⟨_,hAcc,hOff⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F aL hPacket
    obtain ⟨c,hc,x,hx,hmap,hzero,_,honto⟩ :=
      baseStage_nativeRegular_all_of_localPacket G φ F aL hAcc hOff P i o v
    exact ⟨c,hc,x,hx,hmap,hzero,honto⟩
  let C := selectedSection G φ P hw hs v
  obtain ⟨hc,hm,hz⟩ := C.chart_centre
  refine ⟨C.chart,C.realized,0,hc,hm,hz,?_⟩
  have hd := C.hasFDerivAt.fderiv
  intro y
  obtain ⟨x,hx⟩ := hReg s hs i o v y
  exact ⟨x,(DFunLike.congr_fun hd x).trans hx⟩

end JainFirst.Unconditional.RelativeIdentityRegularity
