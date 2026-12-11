# Retained all-strip regularity: two caller projections

This successor corrects two proof applications in the frozen autonomous
cylindrical caller. Root identified the mismatch by reading the exact
production `AllStripsRegular` definition at accepted
`5ceb6c9142e135eea4224b002142c639a39c1206`.

The production proposition is a conjunction containing weight positivity,
the window bound, and regularity of every actual strip. Passing the whole
outgoing or incoming proposition did not supply `LevelRegular` for the
particular original strip `u`. The outgoing proof now passes
`hRegular.1.2.2 u`; the incoming proof passes
`(hRegular.2 he).2.2 u`.

These are exactly two source-line replacements. Reversing them reproduces
every byte of the original 13,089-byte source with SHA256
`53128520891b4d61568faaa50fa8581c3d6371aab26b87e3bcc37476095bee0e`.
All three complete theorem headers, the generic same-C proof, every import,
option and local instance are unchanged. The original source and bundle
commits remain preserved.

The corrected source is 13105 bytes, SHA256
`07f1c7623df775555a8f6ef80a4910efa43e51bf04a58f2d9fc858501064c25d`, Git blob
`95c08634eb8cd32503c04efd6475bbf5582efb95`. `REPAIR.json` records both complete literal
replacements and the exact primary-source pin. This is an independently
identified static API correction, not a reproduced compiler repair or a
claim of fresh acceptance. The audit inventories and all same-data and
literal moving-track qualifications are unchanged.
