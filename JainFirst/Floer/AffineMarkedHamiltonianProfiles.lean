module

public import JainFirst.Floer.AffineHamiltonianPlateaus
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.AffineAnchoredEndCharts

/-! The exact pair profiles under a marked change of representative. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : Domain n} {hn : 1 ≤ n}

/-- An actual marked pullback preserves the profiles on the collars it
carries to the prescribed collars of the target representative. -/
theorem hamiltonianPlateaus_markedPullback
    (R : AffineEndRadii d hn) (S : AffineEndRadii e hn) (D : PolygonData e form)
    (P : Fin (n + 1) → StripData form) (hD : S.HamiltonianPlateaus D P)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (hInput : ∀ i z, z ∈ d.surface →
      ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ ≤ R.input i →
      ‖outputHalfPlaneCoordinate e (f.toFun z) - (finiteCoordinate e i : ℂ)‖ ≤ S.input i)
    (hOutput : ∀ z, z ∈ d.surface →
      R.output ≤ ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d ⟨0,hn⟩ : ℂ)‖ →
      S.output ≤ ‖outputHalfPlaneCoordinate e (f.toFun z) - (finiteCoordinate e ⟨0,hn⟩ : ℂ)‖) :
    R.HamiltonianPlateaus (D.pullback f hf) P := by
  have hMap := PolygonDomain.mapsTo_surface_of_punctures f hf
  constructor
  · intro i z hz hCap x
    ext v
    rw [D.pullback_form_apply f hf z x v, hD.input i (hMap hz) (hInput i z hz hCap) x]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
      (affineNeckCovector_pullback_of_marked (P i.succ).hamiltonian d e i i f (hf 0) (hf i.succ) hz x)
  · intro z hz hExt x
    ext v
    rw [D.pullback_form_apply f hf z x v, hD.output (hMap hz) (hOutput z hz hExt) x]
    let i : Fin n := ⟨0,hn⟩
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
      (affineNeckCovector_pullback_of_marked (P 0).hamiltonian d e i i f (hf 0) (hf i.succ) hz x)

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
