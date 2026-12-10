# Exact centre-coefficient wrapper repair

Original run48608078933/1 compiled Recovery b831 cleanly and failed only at Coefficients89. The source theorem gives the actual spatialCentreJetCoefficient representative, while the goal uses the public sectionCoefficient wrapper for that same object. The original incremental log is3980 bytes, SHA2569e6c67201a1018140cff8b87d0d7ddc7002b31be496505be9abe962667fcb7d1.

The sole repair adds sectionCoefficient to the existing simp-only list. Its original owner uses an exposed public section and the literal body is the same C.tube.spatialCentreJetCoefficient with the same background, domain, coefficient maps and smoothness witnesses. No body of spatialCentreJetCoefficient is unfolded, no new import is added, and no error-note opacity suggestion is treated as a mathematical assumption.

Removing that single name restores every original5910 byte. All theorem headers, original data, weights, radii, rates and bounds remain unchanged. No new compiler or fresh-audit success is claimed.
