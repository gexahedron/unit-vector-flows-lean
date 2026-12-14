module

public import JainFirst.Graph

@[expose] public section

namespace JainFirst
universe u v

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem jainFirstConjecture : JainFirstConjecture.{u,v} := by
  sorry

end JainFirst
