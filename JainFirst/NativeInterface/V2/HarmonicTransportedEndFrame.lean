module

public import JainFirst.NativeInterface.V2.HarmonicTransportedFrame
public import JainFirst.NativeInterface.V2.BlockPolygonSourceTransport
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
import all JainFirst.NativeInterface.V2.AffinePolygonSobolev
import all JainFirst.NativeInterface.V2.HarmonicTransportedFrame
import all JainFirst.Floer.UnaryStripPerturbations

/-! The physical partner and both transported axes on the entire harmonic collar. -/

open Complex Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n-2) → ℝ)
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "R" => harmonicAffineEndRadii d₀.val hn

/-- The chosen reference frame is the full chart differential even up to the straight edges. -/
theorem harmonicSobolevSourceFrame_on_chart (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (S).sourceFrame (((R).chart i).toFun q) =
      fderivWithin ℝ ((R).chart i).toFun (endHalfStrip (decide (i = 0))) q := by
  apply ContinuousLinearMap.ext
  intro v
  rw [SobolevData.sourceFrame_apply, (R).chart_fderivWithin_apply i hq]
  change v.1 • (R).firstSourceVector (((R).chart i).toFun q) +
    v.2 • (I * (R).firstSourceVector (((R).chart i).toFun q)) = _
  rw [(R).firstSourceVector_on_chart i hq, equivRealProdCLM_symm_apply, real_smul, real_smul]
  ring

/-- The pushed reference frame is exactly the moving chart differential. -/
theorem harmonicTransportedFrame_on_chart (p : B) (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    harmonicTransportedFrame hn d₀ δ (p, ((R).chart i).toFun q) =
      fderivWithin ℝ (((A).radii p).chart i).toFun (endHalfStrip (decide (i = 0))) q := by
  let K := (R).chart i
  let U := endHalfStrip (decide (i = 0))
  have hK : K.toFun q ∈ d₀.val.surface := K.mapsTo_surface hq
  have hτ := (harmonicNormalizedSource_transport_contDiffOn hn d₀ p _ hK).differentiableWithinAt (by simp)
  have hD := fderivWithin_comp q hτ ((K.smooth q hq).differentiableWithinAt (by simp)) K.mapsTo_surface
    (UnaryStrip.uniqueDiffOn_endHalfStrip _ q hq)
  have hEq : EqOn ((A).discTransport p ∘ K.toFun) (((A).radii p).chart i).toFun U :=
    fun _ hz ↦ (A).discTransport_chart p i hz
  rw [harmonicTransportedFrame_eq_within hn d₀ δ p hK, harmonicSobolevSourceFrame_on_chart hn d₀ δ i hq]
  exact hD.symm.trans (fderivWithin_congr' hEq hq)

theorem harmonicTransportedPartner_on_chart {p : B} (hp : p ∈ (A).transportParameters)
    (i : Fin (n+1)) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    harmonicTransportedPartner hn d₀ δ (p, ((R).chart i).toFun q) = (0,1) := by
  let w := ((R).chart i).toFun q
  let F := harmonicTransportedFrame hn d₀ δ (p,w)
  have hFrame : F.IsInvertible := harmonicTransportedFrame_invertible hn d₀ δ hp (((R).chart i).mapsTo_surface hq)
  have hF : F (0,1) = I * F (1,0) := by
    dsimp only [F,w]
    rw [harmonicTransportedFrame_on_chart hn d₀ δ p i hq,
      ((A).radii p).chart_fderivWithin_apply i hq,
      ((A).radii p).chart_fderivWithin_apply i hq]
    simp [equivRealProdCLM_symm_apply]
  change F.inverse (I * F (1,0)) = (0,1)
  rw [← hF]
  exact hFrame.inverse_apply_self _

section ActualPerturbation

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O)

local notation "G" => blockFloerGeometry P J hJ degree

theorem blockHarmonicTransportedFrame_on_end (p : B) (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    let e := (((G).polygonData n X d₀.val).endChart i).toFun
    let e' := (((G).polygonData n X ((A).domain p)).endChart i).toFun
    harmonicTransportedFrame hn d₀ δ (p,e q) = fderivWithin ℝ e' (endHalfStrip (decide (i=0))) q := by
  dsimp only
  rw [blockFloerGeometry_chart d₀.val hn P X J hJ degree i hq.2,
    harmonicTransportedFrame_on_chart hn d₀ δ p i hq]
  have he : EqOn (((G).polygonData n X ((A).domain p)).endChart i).toFun
      (((A).radii p).chart i).toFun (endHalfStrip (decide (i=0))) :=
    fun _ h ↦ blockFloerGeometry_chart ((A).domain p) hn P X J hJ degree i h.2
  exact (fderivWithin_congr' he hq).symm

end ActualPerturbation
end JainFirst.NativeInterface.V2
