module

public import JainFirst.Graph

/-!
# Build-wrapper smoke test

A trivial module used to check that the campaign build wrapper publishes a complete
artifact set for the module system.
-/

public section

namespace JainFirst.Unconditional

theorem leanqSmoke : (1 : ℕ) + 1 = 2 := rfl

end JainFirst.Unconditional
