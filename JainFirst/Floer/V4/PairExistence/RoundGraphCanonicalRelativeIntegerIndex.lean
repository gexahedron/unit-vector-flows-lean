module

public import JainFirst.Floer.V4.PairExistence.RoundGraphUnfrozenRelativeIntegerIndex
public import JainFirst.Floer.V4.PairExistence.RoundGraphNativeFrameMaslov
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.Strip

/-!
# The full native relative integer index

For two actual strips with the same ordered Hamiltonian chords, the difference
of the Fredholm indices of their realized section derivatives is the canonical
closed labelled integer of their literal signed square difference. The actual
unfrozen boundary frames, their common-end ambient alignment, and the tangent
determinant sections are all constructed by the preceding results.
-/

public noncomputable section

open Bundle CategoryTheory Complex Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 StripProductTransport JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 2200

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "mid" => stripTransportMidpoint
local notation "endQ" d:arg t:arg => stripCompactEndPoint d t
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The actual closed graph-labelled class of two native strips with the same
ordered chords, represented by the signed difference of their compactified squares. -/
def roundGraphClosedStripDifference {X Y : Option V2.Label}
    {A : StripData (I := Iₛ) (sphereProductForm D)}
    {input output : HamiltonianChord (I := Iₛ) A (L X) (L Y)}
    (u v : Strip A input output) :
    (PolygonClass.boundary (X := TopCat.of P) (V2.graphLabels G)).ker :=
  closedSignedSquareDifference (X := TopCat.of P) (V2.graphLabels G)
    (V2.decoration X) (V2.decoration Y) u.map v.map
    u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
    (fun t ↦ (u.atInput t).trans (v.atInput t).symm)

/-- The full integer relative index of the actual native derivatives is the
canonical tangent-determinant integer of the actual closed labelled class.
No Fredholm-index, Maslov-degree, or class-identification equality is a premise. -/
theorem exists_roundGraphRelativePair_uniform_canonicalIntegerIndexDifference [Nonempty D] :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) (sphereProductForm D))
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u v : Strip (pair X Y) input output) (δ : ℝ), 0 < δ → δ < ε →
      ∃ c₀ c₁ : StripSectionChart (pair X Y) input output 4 δ,
        c₀.SectionRealized (pair X Y) input output (B X) (B Y) ∧
        c₁.SectionRealized (pair X Y) input output (B X) (B Y) ∧
        0 ∈ c₀.core ∧ 0 ∈ c₁.core ∧ c₀.map 0 = u.map ∧ c₁.map 0 = v.map ∧
        c₀.sectionMap 0 = 0 ∧ c₁.sectionMap 0 = 0 ∧
        DifferentiableAt ℝ c₀.sectionMap 0 ∧ DifferentiableAt ℝ c₁.sectionMap 0 ∧
        (fderiv ℝ c₀.sectionMap 0).IsFredholm ∧ (fderiv ℝ c₁.sectionMap 0).IsFredholm ∧
        (fderiv ℝ c₀.sectionMap 0).index - (fderiv ℝ c₁.sectionMap 0).index =
          graphClosedDeterminantMaslov G φ (roundGraphClosedStripDifference G u v) := by
  obtain ⟨ε, hε, hNative⟩ :=
    exists_roundGraphRelativePair_uniform_unfrozenIntegerIndexDifference G φ
  refine ⟨ε, hε, fun pair hH hRound X Y input output u v δ hδ hδε ↦ ?_⟩
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let v₀ := HeightGraphStripMap.ofStrip G X Y v
  obtain ⟨T, S, c₀, c₁, n, e, f, Cbar, E₀, E₁, Γ,
      hCert₀, hCert₁, _, _, hReal₀, hReal₁, hCore₀, hCore₁, hMap₀, hMap₁,
      hZero₀, hZero₁, hDiff₀, hDiff₁, hFred₀, hFred₁, _, heJ, hfJ, _, _,
      hC, _, _, hEP₀, hEP₁, _, _, hΓ, hIndex⟩ :=
    hNative pair hH hRound X Y input output u v δ hδ hδε
  obtain ⟨_, _, hCommon⟩ := exists_roundGraphRelativePair_uniform_commonChordModels G φ
  obtain ⟨_, _, hModels⟩ := hCommon pair hH hRound
  obtain ⟨_, _, _, _, _, _, _, _, hProfiles⟩ := hModels X Y input output
  have hEnd₀ := (hProfiles u).1
  have hEnd₁ := (hProfiles v).1
  have hT (d : Bool) (t : ChordInterval) :
      T.matrixMap (endQ d t) = T.matrixMap (endQ d mid) :=
    T.matrix_end_eq_of_certified hCert₀ d (fun t ↦ hEnd₀ d t) t
  have hS (d : Bool) (t : ChordInterval) :
      S.matrixMap (endQ d t) = S.matrixMap (endQ d mid) :=
    S.matrix_end_eq_of_certified hCert₁ d (fun t ↦ hEnd₁ d t) t
  have hp (d : Bool) :
      heightGraphStripStraightenedMap G X Y φ u₀ (endQ d mid) =
      heightGraphStripStraightenedMap G X Y φ v₀ (endQ d mid) :=
    (hEnd₀ d mid).trans (hEnd₁ d mid).symm
  let C (q : Square) := stripUnitaryComplexFrame (Cbar q.1)
  have hCc : Continuous (fun q : Square ↦ (C q : H (n + 1) →L[ℂ] H (n + 1))) :=
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp Cbar.continuous).comp continuous_fst
  have hCi : Continuous (fun z : Square × H (n + 1) ↦ (C z.1).symm z.2) :=
    ((continuous_stripComplexFrame_symm C hCc).comp continuous_fst).clm_apply continuous_snd
  have hCE (d : Bool) (t : ChordInterval) (x : Fibre) :
      C (endQ d t) (e x) = f (modelComparison T S (endQ d mid) (endQ d mid) x) := hC d x
  have hleft (t : ChordInterval) : u₀.map (0, t) = v₀.map (0, t) :=
    (u.atOutput t).trans (v.atOutput t).symm
  have hright (t : ChordInterval) : u₀.map (1, t) = v₀.map (1, t) :=
    (u.atInput t).trans (v.atInput t).symm
  have hTop := graphClosedDeterminantMaslov_eq_unfrozenDegree G φ u₀ v₀ T S
    e f heJ hfJ (modelComplexReadout e heJ) C hCi hT hS hp hCE hleft hright
    E₀ E₁ hEP₀ hEP₁ Γ hΓ
  exact ⟨c₀, c₁, hReal₀, hReal₁, hCore₀, hCore₁, hMap₀, hMap₁,
    hZero₀, hZero₁, hDiff₀, hDiff₁, hFred₀, hFred₁, hIndex.trans hTop.symm⟩

end JainFirst.Floer.V4
