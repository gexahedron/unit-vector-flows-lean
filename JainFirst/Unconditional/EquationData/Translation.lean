module

public import JainFirst.Unconditional.EquationData.Interfaces

/-!
# Physical data on translation windows of one fixed strip datum

For any strip datum `A`, the unary perturbation datum `UnaryStrip.polygonData A d` is
`fderiv (unaryTime d) · H(unaryTime d, ·)` and `J(unaryTime d, ·)`. A level gauge
`levelGauge d d' c` is a strip translation in the strip coordinates of `d'` and `d`, so it preserves
the intrinsic strip time and its differential (`unaryTime_affineRead_levelGauge`,
`unaryTime_differential_affineRead_levelGauge`). Hence the pulled-back data are literally the data on
`d'` (`levelGaugeInvariant`), and along any sequence of level gauges the sequence of pulled-back
data is constant on `d'.surface`: `EquationConverges` holds on every locus inside `d'.surface`, for
every derivative order (`levelGaugeDataConverges`).

No hypothesis on `A`, on the domains or on the translations is used.
-/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.EquationData

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false

variable {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- A sequence of functions equal to its limit on `s` converges uniformly on `s`. -/
theorem tendstoUniformlyOn_of_forall_eqOn {ι α β : Type*} [UniformSpace β] {F : ι → α → β}
    {f : α → β} {p : Filter ι} {s : Set α} (h : ∀ n, EqOn (F n) f s) :
    TendstoUniformlyOn F f p s := by
  intro U hU
  exact Eventually.of_forall fun n x hx ↦ by rw [h n hx]; exact refl_mem_uniformity hU

/-- **Exact invariance of the unary data of a fixed strip datum under level gauges.** -/
theorem levelGaugeInvariant (A : StripData form) : LevelGaugeInvariant A := by
  intro d d' c z hz v x
  refine ⟨?_, ?_⟩
  · unfold NativeInterface.oneForm
    rw [UnaryStrip.polygonData_oneForm, UnaryStrip.polygonData_oneForm,
      unaryTime_differential_affineRead_levelGauge _ _ _ hz,
      unaryTime_affineRead_levelGauge _ _ _ hz]
  · rw [UnaryStrip.polygonData_endomorphism, UnaryStrip.polygonData_endomorphism,
      unaryTime_affineRead_levelGauge _ _ _ hz]

/-- **Convergence of the pulled-back data of a fixed strip datum along level gauges.** The
sequence is constant on `d'.surface`, so the convergence holds for every order and every compact
set, on every locus inside `d'.surface`. -/
theorem levelGaugeDataConverges (A : StripData form) : LevelGaugeDataConverges (I := I) A := by
  intro dseq d' cs locus hlocus x K _ hK k
  refine ⟨fun w _ ↦ ?_, ?_⟩
  · dsimp only
    refine tendstoUniformlyOn_of_forall_eqOn fun m q hq ↦
      iteratedFDerivWithin_congr (fun q' hq' ↦ ?_) (hK hq) k
    exact (levelGaugeInvariant A (dseq m) d' (cs m) q'.1 (hlocus (mem_prod.1 hq').1) w _).1
  · refine tendstoUniformlyOn_of_forall_eqOn fun m q hq ↦
      iteratedFDerivWithin_congr (fun q' hq' ↦ ?_) (hK hq) k
    change inTangentCoordinates I I id id
        (fun y ↦ ((UnaryStrip.polygonData A (dseq m)).complexStructure
          (affineRead (levelGauge (dseq m) d' (cs m)) q'.1)).toEndomorphism y) x _ =
      inTangentCoordinates I I id id
        (fun y ↦ ((UnaryStrip.polygonData A d').complexStructure q'.1).toEndomorphism y) x _
    congr 1
    funext y
    exact (levelGaugeInvariant A (dseq m) d' (cs m) q'.1 (hlocus (mem_prod.1 hq').1) 0 y).2

end JainFirst.Unconditional.EquationData
