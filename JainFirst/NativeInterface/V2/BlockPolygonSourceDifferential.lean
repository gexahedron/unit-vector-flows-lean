module

public import JainFirst.NativeInterface.V2.BlockPolygonSourceTransport
public import JainFirst.NativeInterface.V2.BlockPolygonSobolev
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.AffineDomainTransportPlane
import all JainFirst.NativeInterface.Sobolev

/-! Literal transport of both cylinder tangent directions of the selected source norm. -/

open Set Function TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {n : ℕ}

variable (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O) (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "F" => blockFloerGeometry P J hJ degree
local notation "F₀" => FloerGeometry.polygonData (blockFloerGeometry P J hJ degree) n X (Subtype.val d₀)

/-- The actual inverse carries the moving ends back with the same coordinates. -/
theorem blockFloerGeometry_harmonicSourceTransport_inverseEnd {p : Fin (n-2) → ℝ}
    (hp : p ∈ (A).transportParameters) (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (A).discTransportInverse p ((((F).polygonData n X ((A).domain p)).endChart i).toFun q) =
      ((F₀).endChart i).toFun q := by
  rw [← blockFloerGeometry_harmonicSourceTransport_end P J hJ degree X hn d₀ p i hq]
  exact (A).discTransportInverse_left hp (((F₀).endChart i).mapsTo_surface hq)

/-- The full real differentials commute on the entire chosen closed half-strip. -/
theorem blockFloerGeometry_harmonicSourceTransport_fderivWithin_end
    (p : Fin (n-2) → ℝ) (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (fderivWithin ℝ ((A).discTransport p) d₀.val.surface (((F₀).endChart i).toFun q)).comp
      (fderivWithin ℝ ((F₀).endChart i).toFun (endHalfStrip (decide (i = 0))) q) =
        fderivWithin ℝ (((F).polygonData n X ((A).domain p)).endChart i).toFun
          (endHalfStrip (decide (i = 0))) q := by
  let c := (F₀).endChart i
  let C := ((F).polygonData n X ((A).domain p)).endChart i
  let U := endHalfStrip (decide (i = 0))
  have hEq : EqOn ((A).discTransport p ∘ c.toFun) C.toFun U :=
    fun _ hz ↦ blockFloerGeometry_harmonicSourceTransport_end P J hJ degree X hn d₀ p i hz
  have hTs := harmonicNormalizedSource_transport_contDiffOn hn d₀ p _ (c.mapsTo_surface hq)
  have hT := hTs.differentiableWithinAt (by simp)
  have hC := (c.smooth q hq).differentiableWithinAt (by simp)
  have hD := fderivWithin_comp q hT hC c.mapsTo_surface (UnaryStrip.uniqueDiffOn_endHalfStrip _ q hq)
  exact hD.symm.trans (fderivWithin_congr' hEq hq)

/-- The Sobolev reference frame transports to the literal `s` and `t` vectors in
moving harmonic coordinates on the open cylinder. -/
theorem blockFloerGeometry_harmonicSourceTransport_cylinderFrame (δ : ℝ)
    (p : Fin (n-2) → ℝ) (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ interior (endHalfStrip (decide (i = 0)))) :
    let c := (F₀).endChart i
    let C := ((F).polygonData n X ((A).domain p)).endChart i
    let S := harmonicPolygonSobolevData d₀.val hn δ
    fderivWithin ℝ ((A).discTransport p) d₀.val.surface (c.toFun q) (S.first (c.toFun q)) =
        fderiv ℝ C.toFun q (1,0) ∧
      fderivWithin ℝ ((A).discTransport p) d₀.val.surface (c.toFun q) (S.second (c.toFun q)) =
        fderiv ℝ C.toFun q (0,1) := by
  dsimp only
  have hSobolev := (blockFloerGeometry_harmonicSobolev P J hJ degree X d₀.val hn δ).2 i q hq
  obtain ⟨hFirst,hSecond,_,_⟩ := hSobolev
  have hDiff := blockFloerGeometry_harmonicSourceTransport_fderivWithin_end
    P J hJ degree X hn d₀ p i (interior_subset hq)
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hq),
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hq)] at hDiff
  constructor
  · rw [hFirst]
    exact DFunLike.congr_fun hDiff (1,0)
  · rw [hSecond]
    exact DFunLike.congr_fun hDiff (0,1)

end JainFirst.NativeInterface.V2
