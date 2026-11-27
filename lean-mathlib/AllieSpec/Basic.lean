import AllieSpec.Basic.Conn
import AllieSpec.Basic.Cubic

/-! # `G_k` is cubic, connected and bridgeless. OWNER: Devin task `basic`. Statements fixed by the lead. -/

namespace AllieSpec

theorem chain_cubic (k : ℕ) (hk : 1 ≤ k) : IsCubic (chainGraph k) := by
  exact chain_cubic_proof k hk

theorem chain_connected (k : ℕ) (hk : 1 ≤ k) : (chainGraph k).Connected := by
  exact chain_connected_proof k hk

theorem chain_bridgeless (k : ℕ) (hk : 1 ≤ k) : IsBridgeless (chainGraph k) := by
  exact chain_bridgeless_proof k hk

end AllieSpec
