module

public import JainFirst.PaperFaithful.CO.Torus
import all JainFirst.PaperFaithful.CO.Torus
import all JainFirst.PaperFaithful.CO.Comparison
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Transport of Smith's special pearl map

Corollary 7.2 concerns a particular source pearl map. Identifying it with a supplied
linear map is an AD11 obligation, separate from the source assertion. This file proves
the transport through chain maps and a homotopy, before applying the native
pearl/chord square. Neither native torus-map bijectivity nor a homology isomorphism
between the two desired endpoints is a premise.
-/

public noncomputable section

open LinearMap

namespace JainFirst.PaperFaithful

section SpecialMap

variable {k A As Z Zs : Type*} [CommRing k]
  [AddCommGroup A] [Module k A] [AddCommGroup As] [Module k As]
  [AddCommGroup Z] [Module k Z] [AddCommGroup Zs] [Module k Zs]
  (d : Module.End k A) (ds : Module.End k As)
  (c : Module.End k Z) (cs : Module.End k Zs)
  (hd : d ∘ₗ d = 0) (hds : ds ∘ₗ ds = 0)
  (hc : c ∘ₗ c = 0) (hcs : cs ∘ₗ cs = 0)

/-- AD11/LI08: the exact source map assertion transports through the displayed
chain comparisons and source-identification homotopy. Each comparison concerns fixed
maps; equal dimensions or an unrelated quasi-isomorphism do not suffice. -/
theorem specialMap_bijective_of_source_homotopy
    (source : As →ₗ[k] Zs) (special : A →ₗ[k] Z)
    (input : A →ₗ[k] As) (output : Zs →ₗ[k] Z) (homotopy : A →ₗ[k] Z)
    (hsource : source ∘ₗ ds = cs ∘ₗ source)
    (hspecial : special ∘ₗ d = c ∘ₗ special)
    (hinput : input ∘ₗ d = ds ∘ₗ input)
    (houtput : output ∘ₗ cs = c ∘ₗ output)
    (hnatural : special - output ∘ₗ source ∘ₗ input =
      c ∘ₗ homotopy + homotopy ∘ₗ d)
    (hInput : Function.Bijective (homologyMap input hd hds hinput))
    (hOutput : Function.Bijective (homologyMap output hcs hc houtput))
    (hSmith72 : Function.Bijective (homologyMap source hds hcs hsource)) :
    Function.Bijective (homologyMap special hd hc hspecial) := by
  have hfirst : (source ∘ₗ input) ∘ₗ d = cs ∘ₗ (source ∘ₗ input) := by
    rw [LinearMap.comp_assoc, hinput, ← LinearMap.comp_assoc, hsource,
      LinearMap.comp_assoc]
  have hcomp : (output ∘ₗ (source ∘ₗ input)) ∘ₗ d =
      c ∘ₗ (output ∘ₗ (source ∘ₗ input)) := by
    rw [LinearMap.comp_assoc, hfirst, ← LinearMap.comp_assoc, houtput,
      LinearMap.comp_assoc]
  have heq := homologyMap_eq_of_sub_eq special (output ∘ₗ (source ∘ₗ input))
    homotopy hd hc hspecial hcomp (by simpa only [LinearMap.comp_assoc] using hnatural)
  rw [homologyMap_comp output (source ∘ₗ input) hd hcs hc hfirst houtput,
    homologyMap_comp source input hd hds hcs hinput hsource] at heq
  rw [heq]
  exact hOutput.comp (hSmith72.comp hInput)

end SpecialMap

end JainFirst.PaperFaithful
