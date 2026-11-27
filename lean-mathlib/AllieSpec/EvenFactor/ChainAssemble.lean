import AllieSpec.EvenFactor.ChainTransport

/-! # Concatenation of stable block representatives in the chain even-factor proof. -/

namespace AllieSpec
namespace EvenFactor

open SnarkOddness Connectivity FragmentOddness GraphCore

/-- Stable representatives of one unrestored chain block, in local coordinates. -/
def blockStableReps (k : Nat) (edges : List Edge) (j : Nat) : List Nat :=
  stableRestoredRoots 28 (unrestoredBlockEdges edges j) (addedPortEdges k edges j)

/-- All stable block representatives, shifted into chain coordinates. -/
def chainStableRepresentatives (k : Nat) (edges : List Edge) : List Nat :=
  (List.range k).flatMap fun j =>
    (blockStableReps k edges j).map fun r => 28*j + r

theorem blockStableReps_spec {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    let edges : List Edge := graphEdges (28*k) H
    4 ≤ (blockStableReps k edges j).length + (addedPortEdges k edges j).length ∧
      (blockStableReps k edges j).Pairwise
        (fun u v => ¬ Connected (unrestoredBlockEdges edges j) u v) ∧
      ∀ r ∈ blockStableReps k edges j, r < 28 ∧
        oddComponent (unrestoredBlockEdges edges j) (List.range 28) r ∧
        (∀ e ∈ addedPortEdges k edges j,
          ¬ Connected (unrestoredBlockEdges edges j) r e.1 ∧
            ¬ Connected (unrestoredBlockEdges edges j) r e.2) := by
  classical
  let edges : List Edge := graphEdges (28*k) H
  have h := stable_representatives_unrestored_block k edges j
    (restoredBlock_even_degree k j hj H hH)
  simpa [blockStableReps] using h

/-- The concatenated shifted stable representatives are pairwise disconnected and odd in
the full chain edge list. -/
theorem chainStableRepresentatives_spec {k : Nat}
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    let edges : List Edge := graphEdges (28*k) H
    (chainStableRepresentatives k edges).Pairwise (fun u v => ¬ Connected edges u v) ∧
      ∀ x ∈ chainStableRepresentatives k edges,
        x < 28*k ∧ oddComponent edges (List.range (28*k)) x := by
  classical
  let edges : List Edge := graphEdges (28*k) H
  have hblockspec : ∀ j, j < k →
      4 ≤ (blockStableReps k edges j).length + (addedPortEdges k edges j).length ∧
        (blockStableReps k edges j).Pairwise
          (fun u v => ¬ Connected (unrestoredBlockEdges edges j) u v) ∧
        ∀ r ∈ blockStableReps k edges j, r < 28 ∧
          oddComponent (unrestoredBlockEdges edges j) (List.range 28) r ∧
          (∀ e ∈ addedPortEdges k edges j,
            ¬ Connected (unrestoredBlockEdges edges j) r e.1 ∧
              ¬ Connected (unrestoredBlockEdges edges j) r e.2) := by
    intro j hj
    exact blockStableReps_spec (k := k) (j := j) hj (H := H) hH
  have hpw : (chainStableRepresentatives k edges).Pairwise (fun u v => ¬ Connected edges u v) := by
    rw [chainStableRepresentatives, List.pairwise_flatMap]
    constructor
    · intro j hjmem
      have hj : j < k := List.mem_range.mp hjmem
      obtain ⟨-, hlocalpw, hprops⟩ := hblockspec j hj
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hlocalpw
      intro a b ha hb hlocal hcE
      obtain ⟨hra, hoda, hstablea⟩ := hprops a ha
      have ht := stable_block_component_in_chain (k := k) (j := j) (r := a) hj
        (H := H) hH hra (by simpa [edges] using hoda)
        (by simpa [edges] using hstablea)
      have hcshift : Connected (shiftedUnrestoredBlockEdges edges j) (28*j+a) (28*j+b) := by
        have hc0 := (ht.2.1 (28*j+b)).mp (by simpa [edges] using hcE)
        simpa [edges] using hc0
      have hclocal : Connected (unrestoredBlockEdges edges j) a b :=
        (shiftedUnrestored_connected_iff edges j a b).mp hcshift
      exact hlocal hclocal
    · have hnr : (List.range k).Nodup := List.nodup_range
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hnr)
      intro a b hamem hbmem hab x hx y hy hcE
      have ha : a < k := List.mem_range.mp hamem
      have hb : b < k := List.mem_range.mp hbmem
      obtain ⟨ra, hra, rfl⟩ := List.mem_map.mp hx
      obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨-, -, hpropsa⟩ := hblockspec a ha
      obtain ⟨hra28, hodra, hstablera⟩ := hpropsa ra hra
      obtain ⟨-, -, hpropsb⟩ := hblockspec b hb
      obtain ⟨hrb28, -, -⟩ := hpropsb rb hrb
      have hta := stable_block_component_in_chain (k := k) (j := a) (r := ra) ha
        (H := H) hH hra28 (by simpa [edges] using hodra)
        (by simpa [edges] using hstablera)
      have hcab : Connected edges (28*a+ra) (28*b+rb) := by
        simpa using hcE
      have hclosed := hta.2.2 (28*b+rb) (by simpa [edges] using hcab)
      have hbounds := (inChainBlock_eq_true_iff a (28*b+rb)).mp hclosed
      omega
  refine ⟨hpw, ?_⟩
  intro x hx
  rw [chainStableRepresentatives] at hx
  obtain ⟨j, hjmem, hxj⟩ := List.mem_flatMap.mp hx
  have hj : j < k := List.mem_range.mp hjmem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hxj
  obtain ⟨-, -, hprops⟩ := hblockspec j hj
  obtain ⟨hr28, hodr, hstabler⟩ := hprops r hr
  have ht := stable_block_component_in_chain (k := k) (j := j) (r := r) hj
    (H := H) hH hr28 (by simpa [edges] using hodr)
    (by simpa [edges] using hstabler)
  constructor
  · omega
  · simpa [edges] using ht.1

theorem sum_map_le_length_of_forall (f : Nat → Nat) (l : List Nat)
    (h : ∀ x ∈ l, f x ≤ 1) :
    (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail : ∀ y ∈ xs, f y ≤ 1 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih' := ih htail
    simp [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem sum_map_boolBit_le_length (p : Nat → Bool) (l : List Nat) :
    (l.map fun j => boolBit (p j)).sum ≤ l.length := by
  apply sum_map_le_length_of_forall
  intro x hx
  unfold boolBit
  cases p x <;> simp

theorem sum_map_pointwise_add_length (l : List Nat) (f g : Nat → Nat) :
    (l.map fun j => f j + g j).sum =
      (l.map fun j => f j).sum + (l.map fun j => g j).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [List.map_cons, List.sum_cons, ih]
    omega

theorem addedPortEdges_sum_eq_bit_sums (k : Nat) (edges : List Edge) (l : List Nat) :
    (l.map fun j => (addedPortEdges k edges j).length).sum =
      (l.map fun j => boolBit (chainLeftActive edges j)).sum +
        (l.map fun j => boolBit (chainRightActive k edges j)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [List.map_cons, List.sum_cons, ih, addedPortEdges_length]
    omega

/-- In a chain there are at most `k-1` positions whose left interface can exist. -/
theorem leftActive_bitSum_le (k : Nat) (edges : List Edge) :
    ((List.range k).map fun j => boolBit (chainLeftActive edges j)).sum ≤ k - 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons]
    have hzero : boolBit (chainLeftActive edges 0) = 0 := by
      unfold chainLeftActive boolBit
      simp
    rw [hzero, Nat.zero_add]
    rw [List.map_map]
    have htail := sum_map_boolBit_le_length
      (fun j => chainLeftActive edges (j + 1)) (List.range m)
    simpa [List.length_range, Function.comp_def, Nat.succ_eq_add_one] using htail

/-- In a chain there are at most `k-1` positions whose right interface can exist. -/
theorem rightActive_bitSum_le (k : Nat) (edges : List Edge) :
    ((List.range k).map fun j => boolBit (chainRightActive k edges j)).sum ≤ k - 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have hlast : boolBit (chainRightActive (m + 1) edges m) = 0 := by
      unfold chainRightActive boolBit
      simp
    have hfirst := sum_map_boolBit_le_length
      (fun j => chainRightActive (m + 1) edges j) (List.range m)
    simp [hlast] at hfirst ⊢
    omega

/-- Summed over all blocks, restored port edges number at most two per internal interface. -/
theorem addedPortEdges_sum_le (k : Nat) (edges : List Edge) :
    ((List.range k).map fun j => (addedPortEdges k edges j).length).sum ≤ 2 * (k - 1) := by
  rw [addedPortEdges_sum_eq_bit_sums k edges (List.range k)]
  have hl := leftActive_bitSum_le k edges
  have hr := rightActive_bitSum_le k edges
  omega

/-- Pointwise block inequalities summed over an initial segment of blocks. -/
theorem block_rep_added_sum_lower_aux {k : Nat}
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    ∀ m, m ≤ k →
      4*m ≤
        ((List.range m).map fun j =>
          (blockStableReps k (graphEdges (28*k) H) j).length).sum +
        ((List.range m).map fun j =>
          (addedPortEdges k (graphEdges (28*k) H) j).length).sum := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp
  | succ m ih =>
    intro hm
    have hm0 : m < k := by omega
    have hmm : m ≤ k := by omega
    have ih' := ih hmm
    have hpoint := (blockStableReps_spec (k := k) (j := m) hm0 (H := H) hH).1
    simp [List.range_succ, List.map_append, List.sum_append]
    omega

/-- The total number of shifted stable representatives, plus the total number of restored
port edges, is at least `4k`. -/
theorem chainStableRepresentatives_length_add_ports_lower {k : Nat}
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    let edges : List Edge := graphEdges (28*k) H
    4*k ≤ (chainStableRepresentatives k edges).length +
      ((List.range k).map fun j => (addedPortEdges k edges j).length).sum := by
  classical
  let edges : List Edge := graphEdges (28*k) H
  have hsum := block_rep_added_sum_lower_aux (k := k) (H := H) hH k (Nat.le_refl k)
  have hlen : (chainStableRepresentatives k edges).length =
      ((List.range k).map fun j => (blockStableReps k edges j).length).sum := by
    rw [chainStableRepresentatives, List.length_flatMap]
    simp
  change 4*k ≤ (chainStableRepresentatives k edges).length +
    ((List.range k).map fun j => (addedPortEdges k edges j).length).sum
  rw [hlen]
  exact hsum

/-- Final counting assembly: stable representatives lower-bound the odd roots of the full
chain factor, and port restorations are bounded by the internal interfaces. -/
theorem chain_oddRoots_lower_counted {k : Nat} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    2*k + 2 ≤ (oddRoots (28*k) (graphEdges (28*k) H)).length := by
  classical
  let edges : List Edge := graphEdges (28*k) H
  obtain ⟨hpw, hodd⟩ := chainStableRepresentatives_spec (k := k) (H := H) hH
  have hfit : ∀ e ∈ edges, e.1 < 28*k ∧ e.2 < 28*k := by
    dsimp [edges]
    exact graphEdges_fit (n := 28*k) (G := H)
  have hrep := oddRoots_lower_of_representatives (28*k) edges hfit
    (chainStableRepresentatives k edges) hpw hodd
  have hlower := chainStableRepresentatives_length_add_ports_lower (k := k) (H := H) hH
  have hports : ((List.range k).map fun j => (addedPortEdges k edges j).length).sum ≤
      2*(k-1) := addedPortEdges_sum_le k edges
  dsimp [edges] at hrep hlower hports
  omega


end EvenFactor
end AllieSpec
