module

public import JainFirst.RelativeArea
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import all JainFirst.RelativeArea
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Naturality needed for the actual block relative-area comparison

The relative integration pairing commutes with smooth maps of embedded pairs.
This includes changing the manifold presentation of a boundary support. The
form comparison is an equality of actual pulled-back differential forms; no
monotonicity or Fredholm-index hypothesis enters this algebraic transport.

The labelled block area must still be compared with its two exact Maslov maps
after applying this transport to the concrete rotation and regrouping maps.
-/

public noncomputable section

open CategoryTheory HomologicalComplex TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Rₘ" => ModuleCat.of ℤ ℝ

/-- Relative integration functionals are natural whenever their ambient cochains agree. -/
theorem relativeHomologyFunctional_naturality {P Q : SSetPair.{0}} (f : P ⟶ Q)
    (n : ℕ) (cP : (P.right.chainComplex Zₘ).X n ⟶ Rₘ)
    (cQ : (Q.right.chainComplex Zₘ).X n ⟶ Rₘ)
    (hP : (SSet.chainComplexMap P.hom Zₘ).f n ≫ cP = 0)
    (hQ : (SSet.chainComplexMap Q.hom Zₘ).f n ≫ cQ = 0)
    (hdP : (P.right.chainComplex Zₘ).d (n + 1) n ≫ cP = 0)
    (hdQ : (Q.right.chainComplex Zₘ).d (n + 1) n ≫ cQ = 0)
    (hc : (SSet.chainComplexMap f.right Zₘ).f n ≫ cQ = cP) :
    SSetPair.homologyMap f Zₘ n ≫ relativeHomologyFunctional Q n cQ hQ hdQ =
      relativeHomologyFunctional P n cP hP hdP := by
  have hchain : (SSetPair.chainComplexMap f Zₘ).f n ≫ relativeCochain Q n cQ hQ =
      relativeCochain P n cP hP := by
    apply (cancel_epi ((P.chainComplexπ Zₘ).f n)).mp
    have hπ := congrArg (fun F ↦ F.f n) (SSetPair.chainComplexπ_naturality Zₘ f)
    simp only [comp_f] at hπ
    rw [← Category.assoc, ← hπ, Category.assoc,
      chainComplexπ_comp_relativeCochain, hc, chainComplexπ_comp_relativeCochain]
  apply (cancel_epi ((P.chainComplex Zₘ).homologyπ n)).mp
  change (P.chainComplex Zₘ).homologyπ n ≫
      homologyMap (SSetPair.chainComplexMap f Zₘ) n ≫ _ = _
  rw [homologyπ_naturality_assoc, homologyπ_comp_relativeHomologyFunctional,
    homologyπ_comp_relativeHomologyFunctional, ← Category.assoc, cyclesMap_i,
    Category.assoc, hchain]

section SmoothPairs

variable {E H F K E' H' F' K' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace H'] [TopologicalSpace K']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {I' : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ F' K'}
  {L M L' M' : Type}
  [TopologicalSpace L] [ChartedSpace H L] [T2Space L] [SigmaCompactSpace L]
  [TopologicalSpace M] [ChartedSpace K M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace L'] [ChartedSpace H' L'] [T2Space L'] [SigmaCompactSpace L']
  [TopologicalSpace M'] [ChartedSpace K' M'] [T2Space M'] [SigmaCompactSpace M']
  [IsManifold I ∞ L] [IsManifold J ∞ M]
  [IsManifold I' ∞ L'] [IsManifold J' ∞ M']
  {i : L → M} {i' : L' → M'}
  (hi : ContMDiff I J ∞ i) (he : Topology.IsEmbedding i)
  (hi' : ContMDiff I' J' ∞ i') (he' : Topology.IsEmbedding i')
  {f : M → M'} {g : L → L'}
  (hf : ContMDiff J J' ∞ f) (hg : ContMDiff I I' ∞ g)
  (hcomm : f ∘ i = i' ∘ g)

/-- The actual smooth-chain map of a commuting square of embedded manifolds. -/
def smoothRelativePairMap : smoothRelativePair hi he ⟶ smoothRelativePair hi' he' :=
  SSetPair.homMk (smoothSingularSubcomplexMap g hg) (smoothSingularSubcomplexMap f hf)
    (by
      change smoothSingularSubcomplexMap g hg ≫ smoothSingularSubcomplexMap i' hi' =
        smoothSingularSubcomplexMap i hi ≫ smoothSingularSubcomplexMap f hf
      rw [← smoothSingularSubcomplexMap_comp, ← smoothSingularSubcomplexMap_comp]
      congr 1
      exact hcomm.symm)

/-- The corresponding map uses the same square on ordinary topological pairs. -/
def continuousRelativePairMap :
    TopPair.of (TopCat.ofHom ⟨i, hi.continuous⟩) he ⟶
      TopPair.of (TopCat.ofHom ⟨i', hi'.continuous⟩) he' :=
  TopPair.ofHom (TopCat.ofHom ⟨f, hf.continuous⟩) (TopCat.ofHom ⟨g, hg.continuous⟩)
    (TopCat.ext fun x ↦ congrFun hcomm.symm x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F']
  [T2Space L] [SigmaCompactSpace L] [T2Space M] [SigmaCompactSpace M]
  [T2Space L'] [SigmaCompactSpace L'] [T2Space M'] [SigmaCompactSpace M']
  [IsManifold I ∞ L] [IsManifold J ∞ M]
  [IsManifold I' ∞ L'] [IsManifold J' ∞ M'] in
private theorem smoothRelativePairMap_forgetful :
    smoothRelativePairMap hi he hi' he' hf hg hcomm ≫ smoothRelativeForgetful hi' he' =
      smoothRelativeForgetful hi he ≫
        TopPair.toSSetPair.map (continuousRelativePairMap hi he hi' he' hf hg hcomm) := by
  ext : 1 <;> exact smoothSingularSubcomplexMap_ι _

/-- The ordinary relative-area pairing commutes with a smooth square preserving the form. -/
theorem relativeArea_naturality {n : ℕ}
    (φ : SmoothForm J M ℝ n) (hφ : mextDeriv φ.val = 0)
    (hvan : mpullback I J i φ.val = 0)
    (ψ : SmoothForm J' M' ℝ n) (hψ : mextDeriv ψ.val = 0)
    (hvan' : mpullback I' J' i' ψ.val = 0)
    (hform : mpullback J J' f ψ.val = φ.val) :
    TopPair.singularHomologyMap (continuousRelativePairMap hi he hi' he' hf hg hcomm)
        Zₘ n ≫ relativeArea hi' he' ψ hψ hvan' = relativeArea hi he φ hφ hvan := by
  apply (cancel_epi (smoothRelativeHomologyIso hi he).hom).mp
  have hnat : (smoothRelativeHomologyIso hi he).hom ≫
        TopPair.singularHomologyMap
          (continuousRelativePairMap hi he hi' he' hf hg hcomm) Zₘ n =
      SSetPair.homologyMap (smoothRelativePairMap hi he hi' he' hf hg hcomm) Zₘ n ≫
        (smoothRelativeHomologyIso hi' he').hom := by
    change SSetPair.homologyMap (smoothRelativeForgetful hi he) Zₘ n ≫
        SSetPair.homologyMap _ Zₘ n =
      SSetPair.homologyMap _ Zₘ n ≫
        SSetPair.homologyMap (smoothRelativeForgetful hi' he') Zₘ n
    rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
      smoothRelativePairMap_forgetful]
  rw [← Category.assoc, hnat, Category.assoc,
    smoothRelativeHomologyIso_hom_comp_relativeArea,
    smoothRelativeHomologyIso_hom_comp_relativeArea]
  apply relativeHomologyFunctional_naturality
  exact (integrationIntCochain_naturality hf ψ.val).trans (by rw [hform])

end SmoothPairs

end JainFirst.Native.Slice.Block
