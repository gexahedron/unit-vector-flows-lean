# Original overlap estimate at the two boundary lines

Status: source-only, UNCOMPILED. Full sliced-inverse action remains Open.

The new `AmbientOrdinaryGrowingBoundary.lean` extends the ambient **value** estimate from the open strip to the closed strip. At fixed R and s, the literal preglue/component difference is continuous in t. The inequality extends from `0<t<1` to `0≤t≤1` by `le_on_closure`, since the overlap condition depends only on s. The proof uses exactly the rate, bound and threshold obtained from the growing interior estimate. It drops the nonnegative derivative term before taking this closure.

The negative and positive theorems retain the production translations +R and -R. They introduce no replacement tube, radius, component, frame or weight. They provide pointwise smallness needed to evaluate the original finite recovery at both boundaries; they do not assert boundary derivatives, exact tangent-plane transport, closed-strip smoothness of the recovered frame or a completed operator inverse.

The preceding `AmbientOrdinaryGrowingOverlap.lean` bytes remain unchanged at SHA256 `6cef30a2245eb6ef7075e51f5015156406fade969f8efd3cfe1140c963a3458e`.

New boundary source:
- SHA256 `081bb88157243ff3b0a5282e908c199ac20a36daaee5a0ac83f40c279d1d109c`
- Git blob `df9558f941fde65f710fd95916b57d48073657fc`
- 6225 UTF-8 bytes; 135 LF-terminated lines.
- Two public theorems and two private helper theorems.
- No proof acceptance until fresh compilation and actual-environment exhaustive audits.
