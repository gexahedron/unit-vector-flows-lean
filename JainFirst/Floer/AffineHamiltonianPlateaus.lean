module

public import JainFirst.Floer.AffineCenteredAdditiveRestrictions
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineTreeNeckCoordinate
import all JainFirst.Floer.AffineTreeNeckHamiltonian
import all JainFirst.Floer.AffineTreeAdditiveHamiltonian
import all JainFirst.Floer.AffinePositiveTransportedHamiltonian
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineMarginHamiltonianGluing
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.Coherence

/-! Exact centered gluing of the Hamiltonians already selected on the component bodies. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {O E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

namespace MarkedAffineSplice

/-- A marked gauge transports the exact pair one-form attached to an output
and an input. Both boundary sides are included in this pullback identity. -/
theorem affineNeckCovector_pullback_of_marked {X : Type} {n m : ℕ} (H : ℝ × X → ℝ)
    (d : Domain n) (e : Domain m) (i : Fin n) (j : Fin m) (f : DiscAutomorphism)
    (hOut : f.toFun (d.puncture 0) = e.puncture 0)
    (hIn : f.toFun (d.puncture i.succ) = e.puncture j.succ)
    {z : ℂ} (hz : z ∈ d.surface) (x : X) :
    (affineNeckCovector H e j (f.toFun z) x).comp (fderivWithin ℝ f.toFun closedDisc z) =
      affineNeckCovector H d i z x := by
  have hMarks (k : Fin 2) : f.toFun ((affineNeckDomain d i).puncture k) = (affineNeckDomain e j).puncture k := by
    fin_cases k
    · change f.toFun ((affineNeckDomain d i).puncture 0) = (affineNeckDomain e j).puncture 0
      simpa only [affineNeckDomain_output] using hOut
    · change f.toFun ((affineNeckDomain d i).puncture 1) = (affineNeckDomain e j).puncture 1
      simpa only [affineNeckDomain_input] using hIn
  have hS := surface_subset_affineNeck d i hz
  have hT := UnaryStrip.unaryTime_automorphism (affineNeckDomain d i) (affineNeckDomain e j) f hMarks hS
  ext w
  have hD := UnaryStrip.unaryTime_differential_automorphism (affineNeckDomain d i)
    (affineNeckDomain e j) f hMarks hS w
  simp only [ContinuousLinearMap.comp_apply, affineNeckCovector, smul_apply, affineNeckTime, hT, hD]

/-- Exact propagation of an existing pair profile through a chosen source gauge. -/
theorem eq_affineNeckCovector_of_pullback {X : Type} {n m : ℕ} (H : ℝ × X → ℝ)
    (d : Domain n) (e : Domain m) (i : Fin n) (j : Fin m) (f : DiscAutomorphism)
    (hOut : f.invFun (e.puncture 0) = d.puncture 0)
    (hIn : f.invFun (e.puncture j.succ) = d.puncture i.succ)
    {y : ℂ} (hy : y ∈ e.surface) (x : X) (K : ℂ →L[ℝ] ℝ)
    (hK : K.comp (fderivWithin ℝ f.toFun closedDisc (f.invFun y)) =
      affineNeckCovector H d i (f.invFun y) x) : K = affineNeckCovector H e j y x := by
  ext w
  have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (fderivWithin ℝ f.invFun closedDisc y w)) hK
  change K (fderivWithin ℝ f.toFun closedDisc (f.invFun y) (fderivWithin ℝ f.invFun closedDisc y w)) =
    affineNeckCovector H d i (f.invFun y) x (fderivWithin ℝ f.invFun closedDisc y w) at h
  have hinv : fderivWithin ℝ f.toFun closedDisc (f.invFun y) (fderivWithin ℝ f.invFun closedDisc y w) = w :=
    inverse_differential f.symm hy.1 w
  rw [hinv] at h
  exact h.trans (congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w)
    (affineNeckCovector_pullback_of_marked H e d j i f.symm hOut hIn hy x))

end MarkedAffineSplice

namespace MarkedAffineSplice.AffineEndRadii

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- These are pointwise equalities of the already selected one-form and the
prescribed ordered-pair forms on the two actual affine collar types. -/
structure HamiltonianPlateaus (D : PolygonData d form) (P : Fin (n + 1) → StripData form) : Prop where
  input (i : Fin n) {z : ℂ} (hz : z ∈ d.surface)
    (h : ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ ≤ R.input i) (x : M) :
    D.hamiltonianForm z x = affineNeckCovector (P i.succ).hamiltonian d i z x
  output {z : ℂ} (hz : z ∈ d.surface)
    (h : R.output ≤ ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d ⟨0,hn⟩ : ℂ)‖) (x : M) :
    D.hamiltonianForm z x = affineNeckCovector (P 0).hamiltonian d ⟨0,hn⟩ z x

theorem hamiltonianPlateaus_of_preparedForm_eq
    (D : PolygonData d form) (P : Fin (n + 1) → StripData form)
    (hD : ∀ z ∈ d.surface, ∀ x, D.hamiltonianForm z x = R.preparedForm P z x) :
    R.HamiltonianPlateaus D P where
  input i {z} hz h x := (hD z hz x).trans (R.preparedForm_input P i x h)
  output {z} hz h x := (hD z hz x).trans (R.preparedForm_exterior P x
    fun j ↦ (R.outputExterior_away_inputCaps j h).le)

theorem polygonData_hamiltonianPlateaus (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) :
    R.HamiltonianPlateaus (R.polygonData P J hJ) P :=
  R.hamiltonianPlateaus_of_preparedForm_eq _ P (fun z _ x ↦ R.polygonData_form P J hJ z x)

private theorem hamiltonianPlateaus_form_on_chart (D : PolygonData d form)
    (P : Fin (n + 1) → StripData form) (hD : R.HamiltonianPlateaus D P) (i : Fin (n + 1))
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) :
    D.hamiltonianForm ((R.chart i).toFun p) x = R.preparedForm P ((R.chart i).toFun p) x := by
  rw [R.preparedForm_on_chart P i hp x]
  have hz := (R.chart i).mapsTo_surface hp
  cases i using Fin.cases with
  | zero =>
    apply hD.output hz _ x
    rw [R.chart_apply 0 hp.2]
    exact R.output_displacement hp
  | succ j =>
    apply hD.input j hz _ x
    rw [R.chart_apply j.succ hp.2]
    exact R.input_displacement j hp

/-- Every actual field with the pair plateaus matches the full strip
when the selected chart is the affine chart of that radius. -/
theorem hamiltonianPlateaus_matches_chart (D : PolygonData d form)
    (P : Fin (n + 1) → StripData form) (hD : R.HamiltonianPlateaus D P) (i : Fin (n + 1))
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) (v : ℝ × ℝ) :
    D.hamiltonianForm ((R.chart i).toFun p) x
      (fderivWithin ℝ (R.chart i).toFun (endHalfStrip (decide (i = 0))) p v) =
      v.2 * (P i).hamiltonian (p.2,x) := by
  rw [R.hamiltonianPlateaus_form_on_chart D P hD i hp x, R.preparedForm_on_chart P i hp x]
  have hd := UnaryStrip.fderivWithin_pullback_time (affineNeckDomain d (endReference hn i)) hp
    ((R.chart i).smooth p hp) (UnaryStrip.uniqueDiffOn_endHalfStrip _)
    (surface_subset_affineNeck d _ ((R.chart i).mapsTo_surface hp))
    (fun q hq ↦ R.time_on_chart i hq.2) v
  have hT := R.time_on_chart i hp.2
  rw [affineNeckCovector, smul_apply, hT]
  exact (congrArg (fun t : ℝ ↦ (P i).hamiltonian (p.2,x) * t) hd).trans (mul_comm _ _)

end MarkedAffineSplice.AffineEndRadii

namespace DomainTree

set_option backward.isDefEq.respectTransparency false

variable (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
  (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
  (hD : ∀ v, (R v).HamiltonianPlateaus (D v) (P v))
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "A₀" => T.affineContract hT p (fun e ↦ le_of_lt (hp e))
local notation "S" => PolygonDomain.surface (T.affineParentDomain hT p hp)
local notation "δ" => T.edgeDilation hT (Prod.fst p)

private theorem centeredInverse_mem_surface (v : Fin (T.edges + 1)) {y : ℂ} (hy : y ∈ S) :
    ((A₀).gauge v).invFun y ∈ (T.domain v).surface := by
  exact T.affineContract_inverse_maps_surface hT p (fun e ↦ (hp e).le) v
    (by rwa [T.fibreSurface_eq_positiveSurface hT p hp v])

include hD in
private theorem centeredTransported_parent_neck_of_plateaus (e : Fin T.edges) {y : ℂ}
    (hy : y ∈ T.affineCenteredOuterCollar hT R p hp e) (x : M) :
    T.affinePositiveTransportedForm hT (T.parent e) (D (T.parent e)) p y x =
      T.affinePositiveTransportedForm hT (T.parent e) (T.affineRootNeckData P e) p y x := by
  let v := T.parent e
  let g := (A₀).gauge v
  let z := g.invFun y
  have hz : z ∈ (T.domain v).surface := T.centeredInverse_mem_surface hT p hp v hy.1
  have hF : (D v).hamiltonianForm z x = (T.affineRootNeckData P e).hamiltonianForm z x := by
    rw [affineRootNeckData, neckPolygonData_form]
    exact (hD v).input (T.slot e) hz hy.2.le x
  simp only [affinePositiveTransportedForm, dite_eq_left hp, sewingImageHamiltonianForm]
  change ((D v).hamiltonianForm z x).comp _ = ((T.affineRootNeckData P e).hamiltonianForm z x).comp _
  rw [hF]

include hD in
private theorem centeredTransported_child_neck_of_plateaus (e : Fin T.edges) {y : ℂ}
    (hy : y ∈ S) (hE : y ∉ T.affineCenteredInnerCollar hT R p hp e) (x : M) :
    T.affinePositiveTransportedForm hT e.succ (D e.succ) p y x =
      T.affinePositiveTransportedForm hT e.succ (T.affineChildNeckData hT P e) p y x := by
  let g := (A₀).gauge e.succ
  let z := g.invFun y
  let C := T.domain e.succ
  have hz : z ∈ C.surface := T.centeredInverse_mem_surface hT p hp e.succ hy
  have hI : δ e * (R e.succ).output < T.affineCenteredNodeDistance hT p (fun f ↦ (hp f).le) e y :=
    lt_of_not_ge (fun h ↦ hE ⟨hy,h⟩)
  have hY : y ∈ ((A₀).contraction.tree.domain ((A₀).contraction.vertex e.succ)).surface := by
    rwa [T.fibreSurface_eq_positiveSurface hT p hp e.succ]
  have hNeck := T.affineContract_neckCoordinate_on_fibre hT p (fun f ↦ (hp f).le) e (hp e) y hY
  change T.affineCenteredNodeDistance hT p (fun f ↦ (hp f).le) e y = _ at hNeck
  rw [hNeck] at hI
  have hEx := lt_of_mul_lt_mul_left hI (edgeDilation_pos T hT p.1 (fun f ↦ (hp f).le) e (hp e)).le
  have hF : (D e.succ).hamiltonianForm z x = (T.affineChildNeckData hT P e).hamiltonianForm z x := by
    rw [affineChildNeckData, neckPolygonData_form]
    exact (hD e.succ).output hz hEx.le x
  simp only [affinePositiveTransportedForm, dite_eq_left hp, sewingImageHamiltonianForm]
  change ((D e.succ).hamiltonianForm z x).comp _ = ((T.affineChildNeckData hT P e).hamiltonianForm z x).comp _
  rw [hF]

include hD in
/-- The same explicit finite sum uses the existing datum on every retained component. -/
theorem affineTreeAdditiveHamiltonianForm_centeredImage_of_plateaus
    (hBound : ∀ e, δ e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (v : Fin (T.edges + 1)) {y : ℂ} (hy : y ∈ T.affineCenteredImageRegion hT R p hp v) (x : M) :
    T.affineTreeAdditiveHamiltonianForm hT D P p y x = T.affinePositiveTransportedForm hT v (D v) p y x := by
  let outer := T.affineCenteredOuterCollar hT R p hp
  let inner := T.affineCenteredInnerCollar hT R p hp
  let F (v : Fin (T.edges + 1)) := T.affinePositiveTransportedForm hT v (D v) p y x
  let N (e : Fin T.edges) := T.affinePositiveTransportedForm hT e.succ (T.affineChildNeckData hT P e) p y x
  rw [T.affineTreeAdditiveHamiltonianForm_root_add_children hT D P hPair p hp hy.1 x]
  change F 0 + ∑ e, (F e.succ - N e) = F v
  refine T.rootedCollarRegion_telescope hT outer inner (T.affineCenteredInner_subset_outer hT R p hp hBound)
    (T.affineCenteredCollars_nested hT R p hp) (T.affineCenteredOuter_siblings_disjoint hT R p hp) F N ?_ ?_ v hy.2
  · intro e he
    exact (T.centeredTransported_parent_neck_of_plateaus hT R D P hD p hp e he x).trans
      (T.affinePositiveTransported_neck_eq hT P p hp e (hPair e) hy.1 x)
  · intro e he
    exact T.centeredTransported_child_neck_of_plateaus hT R D P hD p hp e hy.1 he x

include hD in
/-- Exact source agreement for the already assigned datum on every actual cut. -/
theorem affineTreeAdditiveHamiltonianForm_centeredPullback_of_plateaus
    (hBound : ∀ e, δ e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ (T.affineCenteredCutFamily hT R p hp hBound).region v) (x : M) (w : ℂ) :
    T.affineTreeAdditiveHamiltonianForm hT D P p (((A₀).gauge v).toFun z) x
      (fderivWithin ℝ ((A₀).gauge v).toFun closedDisc z w) = (D v).hamiltonianForm z x w := by
  let g := (A₀).gauge v
  let C := T.affineCenteredCutFamily hT R p hp hBound
  have hy : g.toFun z ∈ T.affineCenteredImageRegion hT R p hp v := by
    rw [← T.affineCenteredCutFamily_image_eq hT R p hp hBound]
    exact ⟨z,hz,rfl⟩
  have h := T.affineTreeAdditiveHamiltonianForm_centeredImage_of_plateaus hT R D P hD p hp hBound hPair v hy x
  have hz' := (C.region_subset_surface v hz).1
  rw [h, affinePositiveTransportedForm, dite_eq_left hp]
  change (D v).hamiltonianForm (g.invFun (g.toFun z)) x
    (fderivWithin ℝ g.invFun closedDisc (g.toFun z) (fderivWithin ℝ g.toFun closedDisc z w)) = _
  rw [g.inverse.1 hz', inverse_differential g hz' w]

end DomainTree

end JainFirst.NativeInterface.V2
