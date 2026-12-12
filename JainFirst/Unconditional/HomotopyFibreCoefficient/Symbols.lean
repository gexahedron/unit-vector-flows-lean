module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.AllNecks
public import JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout

/-!
# Physical symbols in coordinates centred at the source point

A feature contains the local source coordinate and the centre and frame
features. Its derivative need not be a derivative of a preglued solution.
The joint coefficients use both source derivatives of the same readout.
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

variable {F E A C : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The parameter stores the horizontal source origin, the reference
neck, the displaced neck and the supplied Hilbert parameter. -/
def translateSource (a : (Par(C) × Point) × A) : ((ℝ × C) × Point) × A :=
  ((a.1.1.2.2,(a.1.1.1 + a.1.2.1,a.1.2.2)),a.2)

/-- Insert the displacement in the real coordinate only. -/
def insertIncrement (a : Pos(F,C) × (E × ℝ)) : Par(C) × (Jet(F) × E) :=
  ((a.1.2.1,a.1.1,a.1.1 + a.2.2,a.1.2.2.1),a.1.2.2.2,a.2.1)

theorem smooth_translateSource : ContDiff ℝ ∞ (translateSource (C := C) (A := A)) :=
  (contDiff_fst.fst.snd.snd.prodMk
    ((contDiff_fst.fst.fst.add contDiff_fst.snd.fst).prodMk contDiff_fst.snd.snd)).prodMk
    contDiff_snd

theorem smooth_insertIncrement :
    ContDiff ℝ ∞ (insertIncrement (F := F) (C := C) (E := E)) :=
  (contDiff_fst.snd.fst.prodMk (contDiff_fst.fst.prodMk
    ((contDiff_fst.fst.add contDiff_snd.snd).prodMk contDiff_fst.snd.snd.fst))).prodMk
    (contDiff_fst.snd.snd.snd.prodMk contDiff_snd.fst)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]

variable (q : Par(C) × (F × E) → A) (clock : F → Point)
  (J : ((ℝ × C) × Point) × A → A →L[ℝ] A)
  (XH : ((ℝ × C) × Point) × A → A)

local notation "Args" => (Pos(F,C) × (E × ℝ))

/-- The coefficient of the transverse derivative, at the actual displaced neck. -/
def transverse (a : Args) : E →L[ℝ] E :=
  jointPrincipal q clock (J ∘ translateSource) (insertIncrement a)

/-- The undifferentiated term includes the horizontal readout derivatives. -/
def offset (a : Args) : E :=
  jointZeroth q clock (J ∘ translateSource) (XH ∘ translateSource) (insertIncrement a)

/-- Joint smoothness on the open domain of the original tube. -/
theorem smooth_symbols
    (hq : ContDiff ℝ ∞ q) (hc : ContDiff ℝ ∞ clock)
    {O : Set A} (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O))
    (hX : ContDiffOn ℝ ∞ XH (univ ×ˢ O))
    {U : Set (Jet(F) × E)} (ho : IsOpen U)
    (hu : ∀ p : Par(C), ∀ v ∈ U, (p,v) ∈ jointDomain q O)
    {a : Args} (ha : (a.1.2.2.2,a.2.1) ∈ U) :
    ContDiffAt ℝ ∞ (transverse q clock J) a ∧ ContDiffAt ℝ ∞ (offset q clock J XH) a := by
  have hj : ContDiffOn ℝ ∞ (J ∘ translateSource) (univ ×ˢ O) :=
    hJ.comp smooth_translateSource.contDiffOn fun _ hz ↦ ⟨mem_univ _,hz.2⟩
  have hx : ContDiffOn ℝ ∞ (XH ∘ translateSource) (univ ×ˢ O) :=
    hX.comp smooth_translateSource.contDiffOn fun _ hz ↦ ⟨mem_univ _,hz.2⟩
  have hm : jointDomain q O ∈ 𝓝 (insertIncrement a) :=
    mem_of_superset ((isOpen_univ.prod ho).mem_nhds
      (show insertIncrement a ∈ (univ : Set Par(C)) ×ˢ U from ⟨mem_univ _,ha⟩))
        (fun v hv ↦ hu v.1 v.2 hv.2)
  obtain ⟨h₁,h₂⟩ := contDiffOn_jointCoefficients q clock hq hc hj hx
  exact ⟨(h₁.contDiffAt hm).comp a smooth_insertIncrement.contDiffAt,
    (h₂.contDiffAt hm).comp a smooth_insertIncrement.contDiffAt⟩

end JainFirst.Unconditional.HomotopyFibreCoefficient
