# Measured disc corrections: exact original-data application

Baseline: 57721fb0fd8483fda57451baae12a994f5db7b20, with the reviewed sources unchanged from 08cf884.
Decision: PASS as an explicit mathematical application of accepted Newton and continuity results. No newly compiled original-data wrapper is claimed.
Recovery: reconstructed review; fresh metadata/source fingerprints must be checked on the recovered checkout.

## Original contract and fixed choices

Keep the same selected geometric data S = F.data a_L, original finite assignment of attaching points, original epsilon-scale family W, original normalized kernel K_epsilon, original positive radii and original bounds. Use the actual equation W.trineMeasured, source FaceConformalW1p and Lp target with its faceConformalMeasure. Do not replace these with an unweighted norm or a newly selected inverse.

The inverse producer supplies the inverse of D_epsilon restricted to K_epsilon with common bound M, where D is the actual fderiv of the original equation at zero. Include this inverse into E_epsilon to form Q_epsilon. Then DQ = id and range Q = K_epsilon. The original two physical normalizations form Lambda_epsilon : E_epsilon -> R², with K_epsilon = ker Lambda_epsilon, continuously under the prescribed source identifications.

## Existence and one coherent family

The accepted exists_actual_uniform_measured_quadratic_remainder_on_source_ball supplies common rho > 0, C_quad and a full original region/physical-value bound on that source ball. This is a theorem for the actual measured norms and includes the margin below the tubular radius, not merely a formal local differentiability ball.

The original central residual has common bound C_node sqrt(epsilon) on the finite fixed-node carrier. Choose one Newton radius r_N <= rho/2 with 4 M C_quad r_N <= 1, and choose one epsilon_C <= 1 sufficiently small that
2 M C_node sqrt(epsilon) <= r_N/4
throughout the permitted scales. Shrink further only by restricting the original scale domain.

The Newton map on the original closed r_N-ball intersected with range Q is
x -> -Q(f(0) + f(x) - f(0) - Dx).
Its Lipschitz constant is at most 2 M C_quad r_N <= 1/2. It maps the ball to itself. Completeness and the existing exists_unique_zero_in_slice give a zero x_epsilon in the original normalized kernel and the estimate
||x_epsilon|| <= 2 M ||f_epsilon(0)|| <= r_N/4.
Uniqueness is in the actual original ball and kernel, since QD is the identity on range Q.

Choose the family once over the whole allowed scale domain. A later threshold or scale restriction keeps those exact same zeros; no second choice is identified by assertion. Uniform finite-node constants come from finite minima/maxima over the original assignment.

## Continuity at the actual corrected state

Fix a positive base scale a. Use the original local source isomorphisms g_epsilon : E_a -> E_epsilon and original isometric target identifications h_epsilon. Source coefficients, inverse maps and derivative readouts have the prescribed continuity; inverse source maps are locally bounded.

A local C1 ball around zero can be too small to contain x_a. Do not infer joint continuity at x_a from that ball. Instead use the accepted full-region equality DiscEquationContinuity.TrineLiteral.trineEquation_eq_banach. The original continuous background, residual offset, raw state reader, continuous_trineRestoredParameter and contDiffOn_restoredBanachEquation establish continuity at the actual pair (a,x_a). The common source-ball physicalValue margin puts that pair and nearby transported test points strictly inside the restored tubular domain. The full equation, including the residual, is retained.

This actual-regional-zero argument is independent of the radius of local differentiability at zero. The latter remains sufficient for continuity of the transported derivative at zero, used below.

## Rejected naive use of the physical R² normalizations

Newton.continuousAt_symm_sliceZero requires a surjective finite-dimensional normalization when using the projection argument directly. The original inverse contract gives DQ = id and range Q = ker Lambda, but does not state that the physical Lambda : E -> R² is onto. Its two functionals could be dependent. Therefore a direct invocation requiring physical surjectivity is rejected, and adding that hypothesis would strengthen the contract.

Continuity of the kernel alone is not being silently substituted for a constructed projection. The following explicit auxiliary normalization removes the gap.

## Finite-dimensional auxiliary block

Work in fixed base coordinates X = E_a, Y = F_a. Define
Dhat_epsilon = h_epsilon^{-1} D_epsilon g_epsilon,
Qhat_epsilon = g_epsilon^{-1} Q_epsilon h_epsilon,
Lambdahat_epsilon = Lambda_epsilon g_epsilon.
Then Dhat Qhat = id and range Qhat = ker Lambdahat.

Let Z = ker Dhat_a. The restriction of Lambdahat_a to Z is injective: if z is in both kernels, range Qhat = ker Lambdahat gives z = Qhat y and Dhat z = y = 0. Hence Z injects linearly into R² and is finite-dimensional. Choose a linear left inverse ell : R² -> Z of that restriction. It is continuous because its domain is finite-dimensional.

Define
B_epsilon : X -> Y × Z,
B_epsilon x = (Dhat_epsilon x, ell(Lambdahat_epsilon x)).
At the base, its continuous inverse is
(y,k) -> Qhat_a y + k.

The first composition is immediate from Dhat Qhat = id, Lambdahat Qhat = 0, Dhat k = 0 and ell(Lambdahat k) = k. For the other, decompose x as Qhat_a Dhat_a x + (x - Qhat_a Dhat_a x). The latter term lies in Z and has the same Lambdahat value as x, proving the inverse identity.

The original C1 equation continuity at zero makes Dhat_epsilon continuous in operator norm there. Original normalization continuity makes Lambdahat_epsilon continuous. Thus B_epsilon -> B_a in operator norm. The existing openness/Neumann inverse API makes B_epsilon invertible nearby. No continuity of the originally supplied Q_epsilon is assumed.

Set the auxiliary normalization Lambda'_epsilon = ell ∘ Lambdahat_epsilon : X -> Z. It is onto nearby, since the second component of B_epsilon^{-1}(0,k) maps to k.

Its kernel is exactly range Qhat_epsilon. One inclusion follows from Lambdahat Qhat = 0. Conversely, if Lambda'_epsilon x = 0, then
B_epsilon x = (Dhat_epsilon x,0)
             = B_epsilon(Qhat_epsilon Dhat_epsilon x);
injectivity of B_epsilon gives x = Qhat_epsilon Dhat_epsilon x.

Thus this auxiliary finite-dimensional surjective functional describes the same original physical slice, even if the two original physical functionals are dependent. In the zero-dimensional case Z = 0 the same argument applies.

## Apply the existing moving-source continuity theorem

Use the auxiliary normalization in the original moving-source theorem, retaining the original g_epsilon and original isometric target identification. Do not transport the Newton ball to a fixed source norm and quietly keep its radius: g_epsilon need not be isometric.

The theorem's local projection uses a fixed right inverse of Lambda'_a. It gives test points z_epsilon in the original physical slice, with g_epsilon^{-1} z_epsilon -> x_a. Continuity of the original norm reader and the strict interior bound keep them in the original correction ball and region. Actual-regional-zero continuity gives ||f_epsilon(z_epsilon)|| -> 0.

For x_epsilon and z_epsilon in the same original ball and slice, the original contraction estimate gives
||x_epsilon - z_epsilon|| <= 2 M ||f_epsilon(z_epsilon)||.
The local bound on g_epsilon^{-1} proves continuity of the already chosen zero family.

All residual, nonlinear, inverse and norm constants remain the original ones. Target isometries preserve them; source changes are handled only by the moving-source continuity theorem and its norm reader.

## Adapter assessment

The required proof is an application of existing finite-dimensional algebra and Banach inverse continuity: FiniteDimensional.of_injective, a linear left inverse for an injection, continuity of finite-domain linear maps, and the already used Neumann/openness inverse API (including Units.oneSub / Units.isOpen / NormedRing.inverse_continuousAt as applicable to the pinned source). The substantive new display consists of the two inverse compositions and the two kernel inclusions, followed by the accepted Newton continuity theorem.

This is not a new analytic estimate, a geometric kernel construction, physical-normalization surjectivity, or a changing-Sobolev-space theory. Some Lean packaging and algebraic substitutions remain; this review does not manufacture a compiled wrapper receipt. Under the blueprint's mathematical-action granularity it does not create a replacement Open action. The original inverse/normalization producer remains Open with its full original contract.
