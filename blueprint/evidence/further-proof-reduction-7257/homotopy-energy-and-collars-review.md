# Independent review: homotopy recovery energy and broken-face collars

## Provenance and decision

This reconstructs the completed independent review against main `188fe6093c418124f56034e20da6e59f71b024e6`, following the host reset. It is not a claim that the interrupted later graph audit completed or that new Lean code was compiled.

Accept three retirements as direct deductions from retained contracts:

1. `continuation-homotopies--end-breaking-total-energy`;
2. `continuation-homotopies--end-breaking-collar`;
3. `continuation-homotopies--composition-collar`.

The energy proof explicitly uses centre capture from the already required exhaustive extraction. The collar proofs explicitly embed their endpoints in the same originally supplied metric topology. Neither step enlarges an extraction or topology producer.

## 1. The end-breaking energy limit

### Original data and noncircular index bound

Fix the original configuration `e = (v,w,tau0)`, with `tau0 > 0`, `w` the specified native `H_tau0` solution of fixed-parameter index minus one, and `v` the nonstationary autonomous index-one strip at one of its ends. Keep the same complete outer and matched chord paths, original weight, chosen physical phase of `v`, selected relative parameter `c*`, moving tracks and coherent corrections. Write the actual recovered solutions as `(tau_R,g_R)`.

The retained physical-jet producer asserts `tau_R -> tau0`, local convergence of the original unshifted maps `g_R` to `w` in every physical chart derivative, and convergence of the maps shifted by the prescribed physical neck to `v`. Physical equation and finite-energy recovery make them literal native solutions of the original `H_tau_R`, rather than merely zeros of an unrelated equation.

`capped-weights--continuation-parameter-class-addition` asserts the original class identity on these raw recoveries before any collar-topology conclusion. Its statement specifically retains the same physical parameters and components. Its prerequisites include smooth recovery, equation, finite energy, jets, coherent corrections and the original label attachment. It does not depend on end-breaking total energy or on the end-breaking/composition collars.

Apply the retained `parameter-chain-index-identity` to this same class equality. That identity explicitly asserts no limiting statement. The Maslov difference is zero, so the state index of the recovered solution is `(-1)+1 = 0`. Keep the actual collared/capped-class and moving-boundary index attachments that justify the equation. The existing relative area-degree/index attachment and `cylindrical-continuation-energy` then give a uniform bound on the actual source energies for these fixed endpoints and fixed state index.

Individual finite energy or the Newton norm estimate alone is not that bound. The actual global bound remains Open where it was Open. There is no dependency cycle: the raw class-addition producer's identity-collar prerequisite is itself a local parameterized-IFT consequence upstream of recovery energy; general parameter extraction and no-loss energy conservation do not use recovery collars.

### Capture the prescribed autonomous level

Take any physical-neck sequence `R_j -> infinity` and apply the unchanged ordered extraction, chord matching, class conservation, bubble exclusion and low-index classification to a subsequence. At finite limiting parameter, the canonical unshifted central level is retained even if its map is stationary. Uniqueness of local chart limits identifies it with the specified `w`.

To identify the escaping autonomous component, use nonstationarity of `v`. Its energy density has positive integral on some small fixed box contained in a radius-two longitudinal window. Choose a positive tolerance smaller than that integral. Physical-jet convergence, together with the exact autonomous end data, implies that the corresponding window of `g_R`, at the prescribed neck plus a fixed offset, eventually has energy greater than this tolerance.

The original ordered-extraction contract says that all remaining unit-scale concentrations are exhausted. Its exact ordinary template `LevelsExhaust`, in `JainFirst/Unconditional/OrderedLevels/Interfaces.lean`, quantifies **every** positive tolerance: sufficiently far from all extracted centres, every radius-two window eventually has less mass than that tolerance. `OrderedLevels/Audit.lean` includes `not_levelsExhaust_empty`, documenting that a positive-mass window cannot be exhausted by an empty level family.

The transition windows remain in a bounded longitudinal region because `tau_R -> tau0`. The prescribed autonomous neck escapes it. Hence some extracted autonomous centre must lie within bounded distance of the prescribed neck. Since the extracted family is finite, pass to a subsequence retaining the same centre; then pass to a further subsequence where the bounded offset converges. Comparing the physical jets in the two coordinate centres identifies the extracted component with a translate of `v`.

Autonomous translation preserves its energy and the relevant translation orbit. If the boundary record uses a fixed representative, the retained physical phase recovers that representative. No nonautonomous continuation component is quotiented by translation, and the original complete matching chords are retained.

The low-index classification permits only the central `H_tau0` index-minus-one level and one nonstationary autonomous index-one level, without bubbles. Thus the entire extracted list contributing energy is exactly the required pair. This avoids inferring a full limiting building solely from an arbitrary local profile.

### From subsequences to the full limit

Apply the retained `parameter-limit-energy` to that same extraction, with its same levels and actual limit data. It gives energy convergence to `E(w)+E(v)`. The preceding reasoning applies to a subsequence of every sequence of physical necks tending to infinity. A hypothetical sequence whose energies stay a positive distance from that sum contradicts its extracted subsequence. Therefore the full original energy limit holds.

This is not a replacement of general no-loss energy conservation by unit-scale exhaustion. Unit-scale exhaustion only captures the prescribed component. `parameter-limit-energy` still owns the vanishing complementary-neck/tail energy or the equivalent full energy-identity argument, including actual curvature and moving-boundary contributions.

## 2. The end-breaking collar in the original topology

### Locally real target and compact escape

Use the positive-parameter, state-index-zero part `Y` of the original native parametric solution space at the single selected `c*`. The unchanged `native-local-zeros` contract gives jointly open, parameter- and physical-map-preserving native zero homeomorphisms; it explicitly requires restriction to the relative H family when `parameter-sections` is constructed. The latter remains Open and owns those same native/weighted correspondence and relative-boundary realization duties.

At the selected parameter, the original state-plus-neck derivative is onto and has index equal to the original state index plus one, hence one. The retained implicit-function/regular-locus result makes `Y` locally homeomorphic to open real subsets in the actual native topology. This is the existing chart gate used by the original boundary action, not an added H chart-construction task.

Let `Z` carry exactly the metrizable topology required by `parameter-convergence-topology`. Its carrier is the original unbroken nonnegative-parameter solutions together with the listed tagged composition and interior end-breaking configurations. It extends the native topology and identifies convergence with the retained strip-level relation, including the actual parameter, canonical centres, energy and class. That action already requires uniqueness of represented limits and does not assume recovery collars.

Original native continuity gives a continuous raw curve `c(R) = (tau_R,g_R)` in `Y`. The physical jets, class identity and just-derived energy limit make it converge in `Z` to the same tagged end-breaking configuration. It escapes every compact subset of `Y`: otherwise a sequence of necks tending to infinity has a subsequence converging in such a compact subset to an interior point. Inclusion in `Z` would give both that interior limit and the distinct tagged limit, contradicting Hausdorffness.

### Exact-tail proper ray and physical readback

Apply the retained Open `generic-topology--proper-ray` action to this same raw continuous curve, after translating the initial half-ray parameter. It gives one injective continuous proper ray with open positive-ray image, exact old-tail/new-tail cofinality and a pointwise physical-neck readback. Every point is literally one of the original corrected strips at that old neck.

The selector is bounded on bounded new-ray prefixes, tends to infinity at infinity, and has the stipulated two-way divergence property for arbitrary sequences. No continuity or smoothness of the selector is needed or asserted. Physical estimates remain in the original physical variables and at the selected original parameter. The generic proper-ray theorem itself stays Open.

### Endpoint extension without changing topology

Compose the new ray with the original inclusion into `Z`. Raw forward convergence and divergence of the physical readback give convergence to the tagged face at infinity. Extend by that face. On a closed ray with its point at infinity, the source is compact and the map is continuous and injective into Hausdorff `Z`: interior injectivity is supplied by the proper ray, and the face is not an interior point. The standard compact-to-Hausdorff embedding theorem gives an embedding onto its image.

Delete the finite initial endpoint and use the reciprocal coordinate. This is exactly the required half-open collar embedding in the original supplied topology. The punctured image is open in the native positive-parameter target by the proper-ray conclusion.

This does not prove that the entire extended collar image is a neighborhood of the face. The separate `end-breaking-coverage` action stays Open, with its original preglue-closeness, coordinates, converse-equation and value-uniqueness obligations. Its stronger every-tail conclusion still follows by deleting compact finite raw prefixes from its original covering neighborhood and transferring tails through exact cofinality.

## 3. The composition collar

For a fixed composition pair retain the actual curve `tau -> (tau,g_tau)` and the one selected relative parameter. The first coordinate gives injectivity outright. No physical-neck inverse or eventual injectivity estimate is needed.

Original native continuity remains required. `composition-recovered-index` asserts invertibility of the actual fixed-tau state derivative at every sufficiently late recovery in the original continuation section. Through the same joint native zero chart, the parameterized implicit-function theorem gives a local graph over the original tau. Its uniqueness identifies that graph with the continuous original recovery curve near each point. Equivalently, the same state-plus-tau derivative is onto of index one, so the target is locally real and the continuous injective curve is open.

Already formalized topological declarations available for this application are `isOpen_image_of_locallyReal` and `isOpenEmbedding_gluingParam` in `JainFirst/Unconditional/Gluing/CollarGluing.lean`, or `isOpenEmbedding_of_realCoordinates` in `JainFirst/Analysis/NativeCurveLocalFullness.lean`. `NativeCoherentBrokenCollar.collarOfOpenEmbedding` then changes to the reciprocal coordinate. No extra derivative assertion about the physical curve is required.

For the endpoint, the original physical jets identify the two canonical comparison-window components. The previously accepted extraction/classification/no-loss-energy deduction gives full strip-level convergence to that same tagged pair, with the original recovered-index bound and class attachment. `parameter-convergence-topology` realizes that convergence in `Z`. Extend at infinity by the pair and use the continuous injective compact-to-Hausdorff argument on a closed ray, then delete its finite initial endpoint. The original tau parametrization is retained.

Keep `composition-coverage` Open: an embedded arc with the right limit does not cover every nearby native solution without its quantitative converse-gluing inputs. Both H value-uniqueness actions also remain Open; small strong-source Newton balls do not imply their small-value regional uniqueness statements.

## 4. Graph substitutions and inference prerequisites

The original direct consumers are: end-breaking energy goes to end-breaking collar; end-breaking collar goes to end-breaking coverage; composition collar goes to composition coverage. Recursively substitute the original prerequisite unions at the surviving consumers.

Ensure that the surviving end-breaking coverage visibly retains `parameter-limit-energy`, `index-zero-boundary-classification`, `parameter-ordered-levels`, `parameter-chain-index-identity`, raw `continuation-parameter-class-addition`, the actual uniform energy bound, physical jets, native continuity, proper-ray and the same convergence topology. These were already ancestors in the reviewed integration, so no additional action was needed.

Preserve the complete old three records. Do not promote the remaining analytic or topology producers, create a dormant replacement action, change tags or multiplicities, or introduce a new compactification topology. This report is mathematical/source review, not a fresh H implementation or compiler acceptance.
