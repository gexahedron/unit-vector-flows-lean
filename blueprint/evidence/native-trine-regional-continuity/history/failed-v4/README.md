# Continuity v4 — unaccepted failure history

Run 47678442445 / job 146173603303 used proof
0695576bfe0dd96ab302df074eccced557fc11ce and helper
251a8de0ba94d1e93dc1182800479c3cd97b1676. The Tube module compiled, but the
consumer failed strict warning checking because BoundedContinuousFunction.sub_apply
was deprecated. The compiler required its existing target sub_apply instead.
The later one-name repair preserves all public statements and strict flags.

No compiler/artifact acceptance exists for this epoch. The original provider
record and complete job log are retained as provider.json and job.log, with
SHA-256 values respectively
e58f3a360742dfbfea1b68e949ec574ef8cef326c2c60863096820069096beac and
168c1a067a79ee6d1c3bf2f02e585281800ddd41dd25b320be77fa926a8d6d20.
Provider artifact 16000301431 has recorded ZIP digest
7ee35e31a63744d55d18e6aa3550cd11ad0c924016069310ca22d487346fc6d7.
That failed ZIP is unaccepted; it and its binary outputs were not downloaded
or reconstructed for this history packet. Its progress cache is not used by
v5, which restores only the independently accepted first-v2 checkpoint.

Exact hosted helpers, verifier, unexecuted integrator/packager and their
source-bound reviews are preserved as history. They do not grant current
proof acceptance. All seven v5 roots must compile freshly and strictly.
