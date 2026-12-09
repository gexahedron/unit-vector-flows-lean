module

public import JainFirst.Floer.AffineSewingCompression
public import JainFirst.Floer.AffineTreeNeckCoordinate
public import JainFirst.Floer.AffinePreparedHamiltonians
public import JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineSewingCompression
import all JainFirst.Floer.AffineTreeNeckHamiltonian
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.Coherence

/-! Choose simultaneous centered collar margins from the prepared component radii. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- A choice of the separated affine end radii on each of the original components. -/
abbrev AffineTreeEndRadii := ∀ v : Fin (T.edges + 1),
  AffineEndRadii (T.domain v) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 v))

variable (R : T.AffineTreeEndRadii hT)

def affineEdgeOuterRadius (e : Fin T.edges) : ℝ := (R (T.parent e)).input (T.slot e)

/-- Compression is the ratio of the outer radius to the sum of that radius
and the unscaled child output radius. -/
def affineEdgeCompression (e : Fin T.edges) : ℝ :=
  T.affineEdgeOuterRadius hT R e / (T.affineEdgeOuterRadius hT R e + (R e.succ).output)

theorem affineEdgeCompression_mem_Ioo (e : Fin T.edges) : T.affineEdgeCompression hT R e ∈ Ioo 0 1 := by
  have hρ : 0 < T.affineEdgeOuterRadius hT R e := (R (T.parent e)).input_pos (T.slot e)
  have hM : 0 < (R e.succ).output := (R e.succ).output_pos
  have hsum := add_pos hρ hM
  exact ⟨div_pos hρ hsum, (div_lt_one hsum).mpr (lt_add_of_pos_right _ hM)⟩

/-- The actual sewing parameter used by the affine contraction. -/
def affineMarginSewingParameters (p : SewingParameters T.edges b) : SewingParameters T.edges b :=
  compressAffineSewingParameters (T.affineEdgeCompression hT R) p

theorem affineMarginSewingParameters_positive (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    SewingPositive (T.affineMarginSewingParameters hT R p) :=
  (compressAffineSewingParameters_mapsTo _ (T.affineEdgeCompression_mem_Ioo hT R) hp).1

theorem affineMarginSewingParameters_contDiff :
    ContDiff ℝ ∞ (T.affineMarginSewingParameters hT R : SewingParameters T.edges b → SewingParameters T.edges b) :=
  compressAffineSewingParameters_contDiff _ (T.affineEdgeCompression_mem_Ioo hT R)

theorem edgeDilation_le_two_scale (p : Fin T.edges → ℝ) (hp : ∀ i, 0 ≤ p i) (e : Fin T.edges) :
    T.edgeDilation hT p e ≤ 2 * oneNodeScale (p e) := by
  let g := inputGap (T.domain (T.parent e)) (T.slot e)
  let w := T.assembledWidth hT p e.succ
  have hg : 0 < g := inputGap_pos _ _
  have hw : 0 ≤ w := assembledWidth_nonneg T hT p hp e.succ
  have hs : 0 ≤ oneNodeScale (p e) := by
    unfold oneNodeScale
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hp e)))) (by norm_num)
  change (2 * oneNodeScale (p e)) * g / (g + w) ≤ 2 * oneNodeScale (p e)
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hg hw)).mpr
  nlinarith only [mul_nonneg hs hw]

/-- The fixed component radii simultaneously leave room for every positive
edge of the actual compressed affine contraction. -/
theorem affineMarginSewingParameters_inner_lt_outer (p : SewingParameters T.edges b) (hp : SewingPositive p)
    (e : Fin T.edges) :
    let q := T.affineMarginSewingParameters hT R p
    T.edgeDilation hT q.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e := by
  let q := T.affineMarginSewingParameters hT R p
  let a := T.affineEdgeCompression hT R e
  let ρ := T.affineEdgeOuterRadius hT R e
  let M := (R e.succ).output
  have ha : a ∈ Ioo 0 1 := T.affineEdgeCompression_mem_Ioo hT R e
  have hρ : 0 < ρ := (R (T.parent e)).input_pos (T.slot e)
  have hM : 0 < M := (R e.succ).output_pos
  have hq := T.affineMarginSewingParameters_positive hT R p hp
  have hδ := T.edgeDilation_le_two_scale hT q.1 (fun i ↦ (hq i).le) e
  have hsmall : 2 * oneNodeScale (q.1 e) < a := by
    change 2 * oneNodeScale (compressAffineSewingCoordinate a (p.1 e)) < a
    rw [oneNodeScale_compressAffineSewingCoordinate ha]
    nlinarith only [mul_lt_mul_of_pos_left (oneNodeScale_lt (p.1 e)) ha.1, ha.1]
  have hρ' : a * M < ρ := by
    change ρ / (ρ + M) * M < ρ
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (add_pos hρ hM)).mpr
    nlinarith only [mul_pos hρ hρ]
  exact (mul_lt_mul_of_pos_right (hδ.trans_lt hsmall) hM).trans hρ'

/-- Distance from the actual node, expressed in the original parent frame. -/
def affineCenteredNodeDistance (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i)
    (e : Fin T.edges) (y : ℂ) : ℝ :=
  let A := T.affineContract hT p hp
  let D := T.domain (T.parent e)
  ‖outputHalfPlaneCoordinate D ((A.gauge (T.parent e)).invFun y) - (finiteCoordinate D (T.slot e) : ℂ)‖

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The parent input and the child output are literally the same transported
form throughout the centered collar overlap of any actual sewn edge. -/
theorem affineCenteredOverlap_hamiltonianForm (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i) (e : Fin T.edges) (he : 0 < p.1 e)
    (hpair : P (T.parent e) (T.slot e).succ = P e.succ 0) :
    let A := T.affineContract hT p hp
    ∀ y ∈ (A.contraction.tree.domain (A.contraction.vertex e.succ)).surface,
      T.edgeDilation hT p.1 e * (R e.succ).output < T.affineCenteredNodeDistance hT p hp e y →
      T.affineCenteredNodeDistance hT p hp e y < T.affineEdgeOuterRadius hT R e →
      ∀ x : M, sewingImageHamiltonianForm ((R (T.parent e)).polygonData (P (T.parent e)) J hJ) (A.gauge (T.parent e)) y x =
        sewingImageHamiltonianForm ((R e.succ).polygonData (P e.succ) J hJ) (A.gauge e.succ) y x := by
  intro A y hy hIn hOut x
  let G := A.gauge (T.parent e)
  let F := A.gauge e.succ
  let C := T.domain e.succ
  have hs := edgeDilation_pos T hT p.1 hp e he
  have hIn' : (R e.succ).output <
      ‖outputHalfPlaneCoordinate C (F.invFun y) - (finiteCoordinate C (T.affineFirstInput hT e.succ) : ℂ)‖ := by
    have hD := T.affineContract_neckCoordinate_on_fibre hT p hp e he y hy
    change T.affineCenteredNodeDistance hT p hp e y = _ at hD
    rw [hD] at hIn
    exact lt_of_mul_lt_mul_left hIn hs.le
  have hEx (j : Fin (T.arity e.succ)) : 2 * (R e.succ).input j ≤
      ‖outputHalfPlaneCoordinate C (F.invFun y) - (finiteCoordinate C j : ℂ)‖ := by
    exact ((R e.succ).outputExterior_away_inputCaps j hIn'.le).le
  have hRt : ‖outputHalfPlaneCoordinate (T.domain (T.parent e)) (G.invFun y) -
      (finiteCoordinate (T.domain (T.parent e)) (T.slot e) : ℂ)‖ ≤ (R (T.parent e)).input (T.slot e) := hOut.le
  ext v
  change ((R (T.parent e)).polygonData (P (T.parent e)) J hJ).hamiltonianForm (G.invFun y) x
    (fderivWithin ℝ G.invFun closedDisc y v) =
    ((R e.succ).polygonData (P e.succ) J hJ).hamiltonianForm (F.invFun y) x
      (fderivWithin ℝ F.invFun closedDisc y v)
  rw [AffineEndRadii.polygonData_form, AffineEndRadii.polygonData_form,
    (R (T.parent e)).preparedForm_input (P (T.parent e)) (T.slot e) x hRt,
    (R e.succ).preparedForm_exterior (P e.succ) x hEx, hpair]
  exact T.affineContract_neckCovector_on_fibre hT (P e.succ 0).hamiltonian p hp e he y hy x v

end JainFirst.NativeInterface.V2.DomainTree
