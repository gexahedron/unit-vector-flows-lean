module

public import JainFirst.PaperFaithful.CO.Comparison
import all JainFirst.PaperFaithful.CO.Comparison
import all TauCeti.Algebra.Homology.SquareZero

/-!
# The continuation term in the cited PSS inverse theorem

Zapolsky, arXiv:1507.02253v2, Theorem 5.7 (PDF page 106) identifies the Floer-side
PSS composite with a continuation map up to the specified counted homotopy.
Theorem 5.8 (page 107) identifies the pearl-side composite with the identity.
The two source statements are not identical chain-level inverse identities.
The continuation-to-identity homotopy is AD07; adding it supplies the identity
required by the native comparison acceptance. The algebra is proved here.

The maps in the source-statement definitions must be the source's capped PSS,
continuation and family-count maps. These definitions do not realize an arbitrary
finite `MapFamily` as that source model. Class-refined descent, dual grading,
coefficient/capping transport and native source identification remain AD05/AD07.
-/

public noncomputable section

open LinearMap

namespace JainFirst.PaperFaithful

section PSS

variable {R P F : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup F] [Module R F]
  (dP : Module.End R P) (dF : Module.End R F)

/-- LI06/AD05, source form: Zapolsky 5.7 on the fixed capped source maps. Its
right endpoint is continuation, not the identity. Arbitrary chain maps need not
satisfy this equality, and being a finite count presentation does not establish it. -/
def Zapolsky57Statement (forward : F →ₗ[R] P) (reverse : P →ₗ[R] F)
    (continuation homotopy : Module.End R F) : Prop :=
  reverse ∘ₗ forward - continuation = dF ∘ₗ homotopy + homotopy ∘ₗ dF

/-- LI06/AD05, source form: Zapolsky 5.8 on the fixed capped source maps.
The counted pearl-side family has the actual identity as its zero-parameter end.
Its geometric realization is not implied by choosing a linear endomorphism. -/
def Zapolsky58Statement (forward : F →ₗ[R] P) (reverse : P →ₗ[R] F)
    (homotopy : Module.End R P) : Prop :=
  forward ∘ₗ reverse - LinearMap.id = dP ∘ₗ homotopy + homotopy ∘ₗ dP

/-- AD07: the specified actual continuation map is homotopic to the identity by
the specified continuation homotopy. A source theorem about homology independence
does not itself identify these native count maps and their capping normalization. -/
def ContinuationIdentityStatement (continuation homotopy : Module.End R F) : Prop :=
  continuation - LinearMap.id = dF ∘ₗ homotopy + homotopy ∘ₗ dF

/-- AD05/AD07: adding the two actual family homotopies converts the precise
source continuation-composite assertion into the native Floer-side inverse identity.
No base change on homology or extra quasi-isomorphism assumption is used. -/
theorem floerInverseIdentity_of_sourceContinuation
    (forward : F →ₗ[R] P) (reverse : P →ₗ[R] F)
    (continuation hPSS hContinuation : Module.End R F)
    (h57 : Zapolsky57Statement dF forward reverse continuation hPSS)
    (hcont : ContinuationIdentityStatement dF continuation hContinuation) :
    reverse ∘ₗ forward - LinearMap.id =
      dF ∘ₗ (hPSS + hContinuation) + (hPSS + hContinuation) ∘ₗ dF := by
  change reverse ∘ₗ forward - continuation = _ at h57
  change continuation - LinearMap.id = _ at hcont
  calc
    reverse ∘ₗ forward - LinearMap.id =
        (reverse ∘ₗ forward - continuation) + (continuation - LinearMap.id) := by abel
    _ = (dF ∘ₗ hPSS + hPSS ∘ₗ dF) +
        (dF ∘ₗ hContinuation + hContinuation ∘ₗ dF) := by rw [h57, hcont]
    _ = dF ∘ₗ (hPSS + hContinuation) + (hPSS + hContinuation) ∘ₗ dF := by
      rw [LinearMap.comp_add, LinearMap.add_comp]
      abel

/-- LI06/AD05/AD07: square-zero differentials, chain maps and both actual inverse
homotopies imply the two cohomology maps are inverse bijections. This does not
assume either native comparison or equality of the cohomology dimensions. -/
theorem pssMaps_bijective_of_sourceContinuation
    (hdP : dP ∘ₗ dP = 0) (hdF : dF ∘ₗ dF = 0)
    (forward : F →ₗ[R] P) (reverse : P →ₗ[R] F)
    (hforward : forward ∘ₗ dF = dP ∘ₗ forward)
    (hreverse : reverse ∘ₗ dP = dF ∘ₗ reverse)
    (continuation hPSS hContinuation : Module.End R F) (hPearl : Module.End R P)
    (h57 : Zapolsky57Statement dF forward reverse continuation hPSS)
    (h58 : Zapolsky58Statement dP forward reverse hPearl)
    (hcont : ContinuationIdentityStatement dF continuation hContinuation) :
    Function.Bijective (homologyMap forward hdF hdP hforward) ∧
      Function.Bijective (homologyMap reverse hdP hdF hreverse) := by
  have hgf : (reverse ∘ₗ forward) ∘ₗ dF = dF ∘ₗ (reverse ∘ₗ forward) := by
    rw [LinearMap.comp_assoc, hforward, ← LinearMap.comp_assoc, hreverse,
      LinearMap.comp_assoc]
  have hfg : (forward ∘ₗ reverse) ∘ₗ dP = dP ∘ₗ (forward ∘ₗ reverse) := by
    rw [LinearMap.comp_assoc, hreverse, ← LinearMap.comp_assoc, hforward,
      LinearMap.comp_assoc]
  have hleft := homologyMap_eq_of_sub_eq (reverse ∘ₗ forward) LinearMap.id
    (hPSS + hContinuation) hdF hdF hgf (by simp)
    (floerInverseIdentity_of_sourceContinuation dF forward reverse continuation
      hPSS hContinuation h57 hcont)
  have hright := homologyMap_eq_of_sub_eq (forward ∘ₗ reverse) LinearMap.id hPearl
    hdP hdP hfg (by simp) h58
  rw [homologyMap_comp reverse forward hdF hdP hdF hforward hreverse,
    homologyMap_id] at hleft
  rw [homologyMap_comp forward reverse hdP hdF hdP hreverse hforward,
    homologyMap_id] at hright
  have hl (x) : homologyMap reverse hdP hdF hreverse
      (homologyMap forward hdF hdP hforward x) = x := LinearMap.congr_fun hleft x
  have hr (x) : homologyMap forward hdF hdP hforward
      (homologyMap reverse hdP hdF hreverse x) = x := LinearMap.congr_fun hright x
  exact ⟨⟨Function.LeftInverse.injective hl, Function.LeftInverse.surjective hr⟩,
    ⟨Function.LeftInverse.injective hr, Function.LeftInverse.surjective hl⟩⟩

end PSS

end JainFirst.PaperFaithful
