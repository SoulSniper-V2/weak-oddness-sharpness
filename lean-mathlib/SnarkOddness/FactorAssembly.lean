import SnarkOddness.Resistance

namespace SnarkOddness
namespace FactorAssembly

open Resistance GraphCore

structure BlockPaths where
  closed : List (List Nat)
  leftPath : List Nat
  rightPath : List Nat
  deriving Repr

/-- Explicit vertex orders. A port is recorded as a path after cutting its edge. -/
def blockWitness : Bool → Bool → BlockPaths
  | false, false => ⟨
      [[0,1,6,8,5], [2,3,27,12,17,14,9,22,24,19,18,4,7],
        [10,11,16,13,15], [20,21,26,23,25]], [], []⟩
  | false, true => ⟨
      [[0,1,6,4,18,23,26,21,27,12,11,16,13], [2,3,8,5,7], [9,10,15,17,14]],
      [], [19,24,22,25,20]⟩
  | true, false => ⟨
      [[0,5,8,3,27,21,20,25,22,9,14,16,13], [10,11,12,17,15], [18,19,24,26,23]],
      [1,6,4,7,2], []⟩
  | true, true => ⟨
      [[0,5,8,3,27,21,26,24,22,9,14,16,13], [10,11,12,17,15]],
      [1,6,4,7,2], [19,18,23,25,20]⟩

def adjacent (u v : Nat) : Bool :=
  (internalEdges .middle).contains (min u v, max u v)

def walkOK : List Nat → Bool
  | u :: v :: rest => adjacent u v && walkOK (v :: rest)
  | _ => true

def cycleOK (cycle : List Nat) : Bool :=
  decide (3 ≤ cycle.length) && walkOK cycle &&
    adjacent (cycle.getLastD 0) (cycle.headD 0)

def portOK (active : Bool) (port : Edge) (path : List Nat) : Bool :=
  if active then
    decide (path.length % 2 = 1) && walkOK path &&
      decide (path.head? = some port.1 ∧ path.getLast? = some port.2)
  else
    path.isEmpty

def vertices (w : BlockPaths) : List Nat :=
  w.closed.flatten ++ w.leftPath ++ w.rightPath

def coversBlock (vs : List Nat) : Bool :=
  decide (vs.length = 28) &&
    (List.range 28).all (fun v => decide (vs.count v = 1))

def blockWitnessOK (leftActive rightActive : Bool) (w : BlockPaths) : Bool :=
  decide (w.closed.length = 4 - leftActive.toNat - rightActive.toNat) &&
    w.closed.all (fun p => cycleOK p && decide (p.length % 2 = 1)) &&
    portOK leftActive leftPort w.leftPath &&
    portOK rightActive rightPort w.rightPath &&
    coversBlock (vertices w)

theorem blockWitness_checked (leftActive rightActive : Bool) :
    blockWitnessOK leftActive rightActive (blockWitness leftActive rightActive) = true := by
  cases leftActive <;> cases rightActive <;> decide

theorem blockWitness_closed_count (leftActive rightActive : Bool) :
    (blockWitness leftActive rightActive).closed.length =
      4 - leftActive.toNat - rightActive.toNat := by
  cases leftActive <;> cases rightActive <;> decide

def join (right left : List Nat) : List (Bool × Nat) :=
  right.map (fun v => (false, v)) ++ left.reverse.map (fun v => (true, v))

def gluedAdj (u v : Bool × Nat) : Bool :=
  if u.1 = v.1 then adjacent u.2 v.2
  else if u.1 then
    decide ((v.2, u.2) = (19, 1) ∨ (v.2, u.2) = (20, 2))
  else
    decide ((u.2, v.2) = (19, 1) ∨ (u.2, v.2) = (20, 2))

def gluedWalkOK : List (Bool × Nat) → Bool
  | u :: v :: rest => gluedAdj u v && gluedWalkOK (v :: rest)
  | _ => true

def gluedCycleOK (cycle : List (Bool × Nat)) : Bool :=
  decide (3 ≤ cycle.length) && gluedWalkOK cycle &&
    gluedAdj (cycle.getLastD (false, 0)) (cycle.headD (false, 0))

theorem join_cycle_checked (before after : Bool) :
    gluedCycleOK
      (join (blockWitness before true).rightPath (blockWitness true after).leftPath) = true := by
  cases before <;> cases after <;> decide

theorem join_even (before after : Bool) :
    (join (blockWitness before true).rightPath (blockWitness true after).leftPath).length % 2 = 0 := by
  cases before <;> cases after <;> decide

def activeCount : List Bool → Nat
  | [] => 0
  | flag :: rest => flag.toNat + activeCount rest

def closedCount (previous : Bool) : List Bool → Nat
  | [] => (blockWitness previous false).closed.length
  | flag :: rest => (blockWitness previous flag).closed.length + closedCount flag rest

theorem activeCount_le_length (flags : List Bool) : activeCount flags ≤ flags.length := by
  induction flags with
  | nil => decide
  | cons flag rest ih =>
    cases flag <;> simp [activeCount] <;> omega

/-- Closed odd cycles plus both appearances of each active interface account
for exactly four cycles per block before the cuts. The joining cycles are even. -/
theorem closedCount_accounting (previous : Bool) (flags : List Bool) :
    closedCount previous flags + previous.toNat + 2 * activeCount flags = 4 * (flags.length + 1) := by
  induction flags generalizing previous with
  | nil => cases previous <;> decide
  | cons flag rest ih =>
    have h := ih flag
    cases flag <;> cases previous <;>
      simp [closedCount, blockWitness, activeCount] at h ⊢ <;> omega

theorem closedCount_lower (flags : List Bool) :
    2 * (flags.length + 1) + 2 ≤ closedCount false flags := by
  have h := closedCount_accounting false flags
  have hlen := activeCount_le_length flags
  simp at h
  omega

theorem activeCount_replicate (n : Nat) (flag : Bool) :
    activeCount (List.replicate n flag) = n * flag.toNat := by
  induction n with
  | zero => simp [activeCount]
  | succ n ih =>
    rw [List.replicate_succ, activeCount, ih]
    cases flag <;> simp <;> omega

theorem activeCount_append (a b : List Bool) :
    activeCount (a ++ b) = activeCount a + activeCount b := by
  induction a with
  | nil => simp [activeCount]
  | cons flag tail ih => simp [activeCount, ih, Nat.add_assoc]

/-- Every count in the stated spectrum is attained by explicit block paths.
The list has one Boolean for each join in a chain of `n+1` blocks. -/
theorem spectrum_witness (n j : Nat) (hj : j ≤ n) :
    ∃ flags : List Bool, flags.length = n ∧
      closedCount false flags = 2 * (n + 1) + 2 + 2 * j := by
  let flags := List.replicate (n - j) true ++ List.replicate j false
  have hlen : flags.length = n := by simp [flags]; omega
  have hactive : activeCount flags = n - j := by
    simp [flags, activeCount_append, activeCount_replicate]
  refine ⟨flags, hlen, ?_⟩
  have h := closedCount_accounting false flags
  simp [hlen, hactive] at h
  omega

end FactorAssembly
end SnarkOddness
