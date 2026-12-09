module

public import JainFirst.Floer.SplitProductTranslation
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.Floer.SplitProductProjection
import all JainFirst.Floer.SplitProductStrips
import all JainFirst.Floer.SplitProductTranslation
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.Topology.Homeomorph.Quotient

/-! Actual compact-open topologies in the split strip comparison. The
quotient on factor pairs is by one common real shift, including when both
factors move. The maps reuse Mathlib's product and quotient topology APIs. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB) (P : StripData (formA.prod formB))
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
  (hJ : ∀ (t : ℝ) (p : M × N) (w : TangentSpace (I.prod J) p),
    P.complexStructure.tangentEndomorphism (t, p) w =
      (A.complexStructure.tangentEndomorphism (t, p.1) w.1,
        B.complexStructure.tangentEndomorphism (t, p.2) w.2))
  {L₀ L₁ : Set M} {K₀ K₁ : Set N}
  {x y : HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)}

/-- Projection and pairing preserve the actual parametrized strip topologies. -/
def stripHomeomorph : Strip P x y ≃ₜ
    Strip A (chordFst A B P hAform hBform hH x) (chordFst A B P hAform hBform hH y) ×
      Strip B (chordSnd A B P hAform hBform hH x) (chordSnd A B P hAform hBform hH y) where
  toEquiv := stripEquiv A B P hAform hBform hH hJ
  continuous_toFun := by
    apply Continuous.prodMk
    · apply continuous_induced_rng.2
      exact (ContinuousMap.continuous_postcomp ContinuousMap.fst).comp continuous_induced_dom
    · apply continuous_induced_rng.2
      exact (ContinuousMap.continuous_postcomp ContinuousMap.snd).comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.2
    let SA := Strip A (chordFst A B P hAform hBform hH x)
      (chordFst A B P hAform hBform hH y)
    let SB := Strip B (chordSnd A B P hAform hBform hH x)
      (chordSnd A B P hAform hBform hH y)
    have ha : Continuous (fun uv : SA × SB ↦ uv.1.map) :=
      continuous_induced_dom.comp continuous_fst
    have hb : Continuous (fun uv : SA × SB ↦ uv.2.map) :=
      continuous_induced_dom.comp continuous_snd
    exact ContinuousMap.continuous_prodMk.comp (ha.prodMk hb)

/-- Restrict the native homeomorphism to solutions that move in at least
one factor. -/
def nonstationaryStripHomeomorph : {u : Strip P x y // u.Nonstationary} ≃ₜ
    NonstationaryPair A B
      (chordFst A B P hAform hBform hH x) (chordFst A B P hAform hBform hH y)
      (chordSnd A B P hAform hBform hH x) (chordSnd A B P hAform hBform hH y) :=
  (stripHomeomorph A B P hAform hBform hH hJ).subtype
    (strip_nonstationary_iff_projections A B P hAform hBform hH hJ)

/-- The earlier solution equivalence is a homeomorphism for the unchanged
native quotient and the simultaneous-translation factor quotient. -/
def stripModuliHomeomorph : StripModuli x y ≃ₜ
    Quotient (pairedStripTranslation A B
      (chordFst A B P hAform hBform hH x) (chordFst A B P hAform hBform hH y)
      (chordSnd A B P hAform hBform hH x) (chordSnd A B P hAform hBform hH y)) := by
  unfold StripModuli
  exact Homeomorph.Quotient.congr
    (nonstationaryStripHomeomorph A B P hAform hBform hH hJ)
    (stripTranslation_iff_paired A B P hAform hBform hH hJ)

end JainFirst.Floer.SplitProduct
