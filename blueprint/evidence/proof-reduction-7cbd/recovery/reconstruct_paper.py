import pathlib,json,hashlib,subprocess
out=pathlib.Path(__file__).resolve().parent
baseline_path=out/'baseline.tex'
baseline_text=(baseline_path.read_text() if baseline_path.exists() else
    subprocess.check_output(['git','show','57721fb0fd8483fda57451baae12a994f5db7b20:paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex'],text=True))
base=baseline_text
edits=[]
def replace(id,old,new,scope):
 global base
 assert base.count(old)==1,(id,base.count(old))
 edits.append({'id':id,'old':old,'new':new,'scope':scope})
 base=base.replace(old,new)
replace('abstract-transport',r'''An explicit Lagrangian cobordism replaces each pair of equators
by an antidiagonal sphere. Continuation identities and the
triangular form of its strip operator propagate the failure of
$\ker d\subseteq\operatorname{im}d$ through these replacements.
The final generator space is therefore nonzero, giving the required
intersection. The square-zero calculation is needed only for the
local vertex factor. The argument also yields flows with real
algebraic coordinates.''',r'''An explicit Lagrangian cobordism replaces each pair of equators
by an antidiagonal sphere. Its triangular strip operator and continuation
homotopies transport the failure of $\ker d\subseteq\operatorname{im}d$
through the replacements. Only the local vertex calculation requires
a square-zero identity. The final generator space is nonzero, giving
the required intersection. The argument also yields flows with real
algebraic coordinates.''','Recovered from complete final PDF abstract on page 1.')
replace('composition-notation',r''' d'i=id,\qquad dp=pd',\qquad
 \id_C=pi+dh+hd.''',r''' d'\circ i=i\circ d,\qquad d\circ p=p\circ d',\qquad
 \id_C=p\circ i+d\circ h+h\circ d.''','Exact earlier terminology patch.')
new_unbroken=r'''\paragraph{Unbroken continuation limits.}
Suppose an extraction for a fixed continuation equation has only
its central level and no concentration point. Vanishing energy on
windows escaping that level makes every sufficiently remote slice
uniformly close to the finite set of complete endpoint chords.
Choose disjoint small neighbourhoods of those chords in the uniform
path metric. The continuous slice path stays in their union on each
tail; its prescribed endpoint limit forces it to stay in the
neighbourhood of that same chord. This gives uniform tail control
without a common exponential decay rate. Convergence on a compact
central rectangle, together with the prescribed chords of the
central limit, gives uniform convergence on the compactified strip
along the original extraction subsequence. Conservation of the
original relative class, with the collar and cap identifications
in the moving case, and the relative index formula give the same
index for that central limit.

'''
replace('unbroken-continuation-limits',r'\paragraph{Maslov-two discs and point constraints.}',new_unbroken+r'\paragraph{Maslov-two discs and point constraints.}','Recovered in full from final PDF page 12; complete chords, same subsequence, same class/index inputs retained.')
start=base.index(r'\paragraph{Continuous correction families.}')
end=base.index(r'\paragraph{Zeros and the physical equation.}',start)
old_correction=base[start:end]
new_correction=r'''\paragraph{Correction by contraction.}
One quantitative contraction argument suffices for continuation
breaking, composition, and breakings at either end of a homotopy
strip; see also \cite[Section~3.3]{Sa99} for the standard pregluing,
right-inverse and quadratic-estimate construction. Fix the required
finite set of configurations, including their full matching chords
and chosen component representatives. For each of them, write
$\mathcal F_R:E_R\to Y_R$ for the equation in its weighted
coordinates and $D_R$ for its derivative at zero. The Banach spaces
may depend on the configuration. When a component has a translation
parameter, its prescribed continuous linear normalization
$\lambda_R:E_R\to\mathbb R$ fixes that translation; we call
$\ker\lambda_R$ the \emph{phase slice}. Let $Q_R$ be the given
inverse on the prescribed slice, followed by its inclusion in $E_R$,
so that
\[
 D_RQ_R=\id,\qquad \|Q_R\|\le M,\qquad
 \operatorname{im}Q_R=\ker\lambda_R.
\]
For composition set $\lambda_R=0$, so the slice is all of $E_R$.
At an end breaking of a homotopy strip, the source also contains
the real displacement of the homotopy parameter, in its prescribed
interval. On a common closed ball of radius $r_0$, the nonlinear
remainder satisfies
\[
 \begin{gathered}
 N_R(x)=\mathcal F_R(x)-\mathcal F_R(0)-D_Rx,\\
 \|N_R(x)-N_R(y)\|\le L(\|x\|+\|y\|)\|x-y\|.
 \end{gathered}
\]
Choose $0<r<r_0$ with $4MLr<1$, and increase the threshold until
$M\|\mathcal F_R(0)\|<r/4$. The Newton map is a contraction on
the closed $r$-ball in the slice. It gives a unique zero $x_R$
there, with
\[
 \|x_R\|\le2M\|\mathcal F_R(0)\|<r/2.
\]
Take a common minimum of the finitely many positive radii and
decay rates, and a common maximum of the bounds; then increase
the final threshold for those common constants. The residual
estimate then gives $\|x_R\|\le Ce^{-\kappa R}$ with $\kappa>0$
for every required configuration. This constructs one family on
the original equations. Every later use keeps that choice;
increasing a threshold only restricts it.

For continuity at a base neck $a$, use the given local source
isomorphisms $g_R:E_a\to E_R$ and target identifications. Their
weighted coefficient fields, inverses and first spatial derivatives
depend continuously on $R$ in the supremum norm. Hence the induced
maps into the fixed ambient space of weighted first jets vary
continuously in operator norm, and $g_R^{-1}$ is locally bounded.
The full equation, including the pregluing residual, is jointly
continuous near the actual pair $(a,x_a)$ in these coordinates.
For a continuation breaking this follows by evaluating the
continuous coefficient fields and residual on the original open
coordinate region. For the homotopy constructions, the
equation-continuity estimates supply a common source ball
containing all the corrections, with its image inside the original
coordinate and displacement domains. The radius $r$ above is also
chosen smaller than that radius. A possibly smaller ball around
zero, chosen separately at each $a$, would not establish continuity
at $x_a$.

For a configuration with a phase, $\lambda_Rg_R$ is nonzero and
continuous in dual norm. A fixed right inverse of the base phase
functional at $a$ gives projections of $x_a$ onto the kernels of
$\lambda_Rg_R$; equivalently, transport $x_a$ and subtract its phase
using a transported vector whose phase stays nonzero. Thus there
are $z_R$ in the actual slices with $g_R^{-1}z_R\to x_a$.
Continuity of $(R,x)\mapsto\|g_Rx\|$ and the strict interior
estimate keep $z_R$ in the original correction ball. For composition
take the transported $x_a$ itself. Joint equation continuity gives
$\|\mathcal F_R(z_R)\|\to0$, and the same contraction estimate gives
\[
 \|x_R-z_R\|\le2M\|\mathcal F_R(z_R)\|.
\]
The local bound on $g_R^{-1}$ proves continuity of the already chosen
zeros. Neither a neck derivative of the equation nor continuity of
the chosen inverses is needed.

The same construction applies to the local disc gluings with the
original source and target norms, after fixing the finite assignment
of attaching points. Their residual is $O(\sqrt\varepsilon)$, so
one common small scale puts the corrections strictly inside the
Newton ball. Continuity at each positive scale uses the original
source identifications and the isometric target identifications.
Near the selected zero, the equation is a composition of the
continuous background, residual and pointwise evaluation maps
with a smooth map between Banach spaces. The uniform source-ball
estimate keeps the pointwise coordinate values strictly inside the
tubular radius. This proves joint continuity there, independently
of the size of the local differentiability ball at zero.

The disc gluing construction imposes two linear normalization
equations; the corresponding functionals need not be independent.
Work in the fixed coordinates of a positive base scale $a$, with
source $X$ and target $Y$. Write the transported derivative, right
inverse and normalization as
\[
 \widehat D_\varepsilon:X\to Y,\qquad
 \widehat Q_\varepsilon:Y\to X,\qquad
 \widehat\Lambda_\varepsilon:X\to\mathbb R^2.
\]
They satisfy
\[
 \widehat D_\varepsilon\widehat Q_\varepsilon=\id,\qquad
 \operatorname{im}\widehat Q_\varepsilon
 =\ker\widehat\Lambda_\varepsilon.
\]
The restriction of $\widehat\Lambda_a$ to $Z=\ker\widehat D_a$
is injective, so $Z$ is finite-dimensional. Choose a continuous
linear left inverse $\ell:\mathbb R^2\to Z$ of that restriction.
The block operator
\[
 B_\varepsilon v=
 (\widehat D_\varepsilon v,\ell\widehat\Lambda_\varepsilon v)
 :X\longrightarrow Y\oplus Z
\]
has inverse $B_a^{-1}(y,k)=\widehat Q_a y+k$ at $a$.
The original $C^1$ equation continuity at zero and continuity
of the normalizations imply $B_\varepsilon\to B_a$ in operator
norm. The Neumann-series criterion makes $B_\varepsilon$ invertible
nearby. Its second component $\ell\widehat\Lambda_\varepsilon$
is therefore surjective and has kernel exactly
$\operatorname{im}\widehat Q_\varepsilon$: apply $B_\varepsilon$
to $v$ and $\widehat Q_\varepsilon\widehat D_\varepsilon v$.
This auxiliary functional describes the same physical slice.
The preceding projection and contraction argument now proves
continuity of the disc corrections, using the original norms
and constants.

'''
replace('shared-contraction-and-disc-block',old_correction,new_correction,'Recovered in full from final PDF pages 12–15; includes the 6 terminology edits inside this replacement and the added zero-phase composition sentence.')
anchor=r'''is needed.

For each compact end pair, compare the ordinary data defining'''
block=r'''is needed.

The end-block identifications transport these same maps directly.
If $\Psi:C\longrightarrow E_1\oplus E_2$ and
$\Theta:S\longrightarrow E_0$ are the chosen linear isomorphisms
with $D\Psi=\Psi d$ and $Q_0\Theta=\Theta q$, set
\[
 i=\Theta^{-1}F\Psi,\qquad
 p=\Psi^{-1}G\Theta,\qquad
 h=\Psi^{-1}H\Psi.
\]
Conjugating \eqref{eq:test-curve-retract} gives
$q\circ i=i\circ d$, $d\circ p=p\circ q$ and
$\id_C=p\circ i+d\circ h+h\circ d$.
Thus the three identities transport directly once these
isomorphisms and the original counted identities are known.
This uses the same selected end data and the same counted maps;
comparison with independently selected ordinary data is the next
step.

For each compact end pair, compare the ordinary data defining'''
replace('same-counted-map-transport',anchor,block,'Recovered from the full final PDF page 32 and its three displayed conjugated maps.')
replace('retain-fixed-weight',r'''Use a boundary-adapted chart $b\mapsto u_b$ on an exponentially
weighted $W^{1,p}$ space, with $p>2$ and a sufficiently small
positive weight.''',r'''Use a boundary-adapted chart $b\mapsto u_b$ in the same weighted
$W^{1,4}_\delta$ space, at the positive weight $\delta$ fixed above.''','Exact earlier important terminology patch, verified in final page 56.')
replace('same-height-local-square',r'''The square identity of \Cref{sec:intersection} gives $D^2=0$.''',r'''Apply the curved boundary identity of \Cref{sec:intersection}
to this same selected local height datum and its original weights.
The two boundary potentials cancel for the inverse incident
coefficients, so the resulting four-generator matrix satisfies
$D^2=0$.''','Recovered verbatim in prose from final PDF page 57.')
replace('locally-interval',r'''The regular slice charts make $X$ locally real.''',r'''The regular slice charts make $X$ locally homeomorphic to open
intervals in $\R$.''','Terminology-only replacement, matching the earlier requested definition.')
replace('s-autonomous-definition',r'''joint derivative implies $k\ge-1$. Every nonstationary autonomous
level at either cylindrical end has positive index, while a
stationary level has index zero.''',r'''joint derivative implies $k\ge-1$. Here an \emph{autonomous level}
is a strip for an endpoint equation whose data are independent of
the longitudinal coordinate $s$. Every such nonstationary level
has positive index, while a stationary level has index zero.''','Recovered from final PDF page 27.')
replace('standard-smooth-convergence',r'''bound applies before extraction. The unshifted physical jets
converge to $w$, and $\tau_R\to\tau_0$; these identify the central
component of every extracted limit.''',r'''bound applies before extraction. The unshifted corrected maps
converge to $w$ in $C^\infty$ on compact subsets of the closed
strip, and $\tau_R\to\tau_0$; these identify the central component
of every extracted limit.''','Mathematically equivalent reconstruction of earlier terminology patch; new layout/hash must be reviewed.')
replace('translated-window-convergence',r'''Convergence of the translated physical jets gives a positive
lower bound for the energy in that window of $g_R$.''',r'''Smooth convergence on the prescribed translated window gives a
positive lower bound for the energy in that window of $g_R$.''','Mathematically equivalent reconstruction of earlier terminology patch.')
replace('limit-map-identification',r'''subsequence, its offset converges, and the physical jets identify
the extracted component with a translate of $v$.''',r'''subsequence, its offset converges, and smooth local convergence
identifies the extracted component with a translate of $v$.''','Mathematically equivalent reconstruction of earlier terminology patch.')
replace('source-energy-phrase','gives a common source energy $E_0$.','gives a common energy bound $E_0$.','Standard terminology; no change to the original energy bound.')
replace('original-energy-phrase','The original-energy bound and the chain form of','The energy bound and the chain form of','Standard terminology; original equation and assumptions unchanged.')
(out/'reconstructed.tex').write_text(base)
(out/'reconstruction-edits.json').write_text(json.dumps({'baseline':'57721fb0fd8483fda57451baae12a994f5db7b20','baselineTexSha256':hashlib.sha256(baseline_text.encode()).hexdigest(),'reconstructedTexSha256':hashlib.sha256(base.encode()).hexdigest(),'notClaimedByteIdenticalToLostFinal':True,'edits':edits},ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'replacements':len(edits),'reconstructedTexSha256':hashlib.sha256(base.encode()).hexdigest(),'output':str(out/'reconstructed.tex')},indent=2))
