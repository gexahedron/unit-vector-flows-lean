module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients

/-!
# The relative boundary shear at a displaced source origin

Keep the original centre and frame readout. A parameter records the
source origin s and both necks, so this is a single smooth function
even when the reference neck varies.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

open JainFirst.Pairwise JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
  NativeRelativeContinuationSection NativeRelativeContinuationSection.Coefficients
  NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))
local notation "Par(" C ")" => (ℝ × ℝ × (ℝ × C))
local notation "Pos(" F "," C ")" => (ℝ × ℝ × C × Jet(F))

open NativeRelativeContinuationMoving NativeRelativeContinuationMoving.Readout

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Λ" => HilbertParameters
local notation "Pair" => (HilbertParameters × HilbertParameters)
local notation "Parameter" => ℝ × (Λ × Λ)

variable {Index : Type} [Fintype Index]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion Index

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (clock : X → Point) (readout : X × ((ℂ × (R² × R²)) × (Index → R²)) →
    ((ℂ × (Vec3 × Vec3)) × (Index → Vec3)))

/-- The lower-boundary motion between the reference neck and its displaced value. -/
def movingTime (p : Par(Pair) × X) : ℝ :=
  relativeFiniteClock forward p.1.2.1
    (p.1.2.2.1,(p.1.1 + (clock p.2).1,(clock p.2).2))

theorem smooth_movingTime (hc : ContDiff ℝ ∞ clock) :
    ContDiff ℝ ∞ (movingTime forward clock) := by
  have hs : ContDiff ℝ ∞ (fun p : Par(Pair) × X ↦ p.1.1 + (clock p.2).1) :=
    contDiff_fst.fst.add (hc.comp contDiff_snd).fst
  have ht : ContDiff ℝ ∞ (fun p : Par(Pair) × X ↦ (clock p.2).2) := (hc.comp contDiff_snd).snd
  exact (contDiff_const.sub ht).mul
    (((contDiff_compactClock_stripParameter forward).comp
      (contDiff_fst.snd.snd.fst.prodMk hs)).sub
        ((contDiff_compactClock_stripParameter forward).comp (contDiff_fst.snd.fst.prodMk hs)))

local notation "motion" => shearReadout W (movingTime forward clock) readout

omit [Fintype Index] in
/-- Equality on a neighbourhood gives equality of the two horizontal
derivatives of the physical readout, as well as the vertical one. -/
theorem moving_readout_germ (hc : ContDiff ℝ ∞ clock)
    {T s S z σ : ℝ} (h : Represents T s S z) (hσ : σ ∈ Icc (-1 : ℝ) 1)
    (c c' : HilbertParameters × HilbertParameters) {k : X} (hk : (clock k).1 = 0)
    (v : Fibre) :
    (fun y ↦ motion ((s,T,T+σ,c),y)) =ᶠ[𝓝 (k,v)] fun y ↦ motion ((z,S,S+σ,c'),y) := by
  have h0 : (clock k).1 ∈ Ioo (-1 : ℝ) 1 := by rw [hk]; constructor <;> norm_num
  have he : ∀ᶠ y : X × Fibre in 𝓝 (k,v), (clock y.1).1 ∈ Ioo (-1 : ℝ) 1 :=
    ((hc.continuous.comp continuous_fst).fst.continuousAt).eventually (isOpen_Ioo.mem_nhds h0)
  filter_upwards [he] with y hy
  exact congrArg (fun t ↦ NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W t (readout y))
    (h.moving_clock (Ioo_subset_Icc_self hy) hσ forward (clock y.1).2)

end JainFirst.Unconditional.HomotopyFibreCoefficient
