# Owner ca35 compiler delta: composed-clock normalization

Executed source ca35106c3063b8ab3e393a5934d9a1f21e9f5a7a, run48655503891/job149542078895.
Complete primary packet3c3b97aee90a2825992ca1e11404d9fd22b2c6ae; raw SHA256025ddd4882d2ff63d0878ded675e530cf8888d7c9222a311aae9a3b1b724cd4e,229837 UTF8 bytes.

OriginalDiscParentInteriorJunction.lean:
old185a477446128fda15b8e2d36f1b2858ebb34f53
newbf081deda0d234d40e812efc210153fc676e1d98

The sole source change restores Function.comp_apply to the final hHigh simp list, alongside the unchanged div_div and mul_comm (zParent.im/4). The explicit Tendsto ratio change from the previous repair remains. The complete diagnostic confirms that hh still contains (orig ∘ τ)n whereas the exposed target has orig(τn). This single normalization matches those exact functions.

Whole-file inverse replacement was mechanically checked. Every public proposition, proof premise, radius, selector, map, sign, and guard is unchanged. The original clock remains orig∘τ. No warning suppression, axiom or assumption is added. The two existing clean owner roots do not require source changes.

This is an owner source repair, not executable acceptance of the edited blob. Root independently reviews and promotes it.
