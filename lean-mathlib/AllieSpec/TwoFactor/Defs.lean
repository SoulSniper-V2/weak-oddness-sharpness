import AllieSpec.Chain

/-! # Explicit uniform two-factor witness, in block-local coordinates.

The vertex type here is `Fin k × Fin 28` (block number, local vertex), which
avoids division and modulo reasoning.  It is transported to `Fin (28 * k)` at
the end.  The internal pattern is the middle-block legacy pattern.  At the two
outer ends the two port paths are closed by the port edges present there; every
internal join is active. -/

namespace AllieSpec
namespace TwoFactor

abbrev TFV (k : ℕ) := Fin k × Fin 28

/-- Internal-neighbor data, used for finite kernel checks against `hEdges`. -/
def internalNeighbors : Fin 28 → List (Fin 28)
  | 0 => [5, 13]
  | 1 => [6]
  | 2 => [7]
  | 3 => [8, 27]
  | 4 => [6, 7]
  | 5 => [0, 8]
  | 6 => [1, 4]
  | 7 => [2, 4]
  | 8 => [3, 5]
  | 9 => [14, 22]
  | 10 => [11, 15]
  | 11 => [10, 12]
  | 12 => [11, 17]
  | 13 => [0, 16]
  | 14 => [9, 16]
  | 15 => [10, 17]
  | 16 => [13, 14]
  | 17 => [12, 15]
  | 18 => [19, 23]
  | 19 => [18]
  | 20 => [25]
  | 21 => [26, 27]
  | 22 => [9, 24]
  | 23 => [18, 25]
  | 24 => [22, 26]
  | 25 => [20, 23]
  | 26 => [21, 24]
  | _ => [3, 21]

/-- First internal neighbor.  This is the unique internal neighbor at the four
port vertices and the first table neighbor everywhere else. -/
def baseN1 : Fin 28 → Fin 28
  | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 6 | 5 => 0 | 6 => 1
  | 7 => 2 | 8 => 3 | 9 => 14 | 10 => 11 | 11 => 10 | 12 => 11 | 13 => 0
  | 14 => 9 | 15 => 10 | 16 => 13 | 17 => 12 | 18 => 19 | 19 => 18 | 20 => 25
  | 21 => 26 | 22 => 9 | 23 => 18 | 24 => 22 | 25 => 20 | 26 => 21 | _ => 3

/-- Second internal neighbor away from the ports.  The values at port vertices
are unused placeholders; their real second neighbor is supplied by a port or
join edge. -/
def baseN2 : Fin 28 → Fin 28
  | 0 => 13 | 1 => 0 | 2 => 0 | 3 => 27 | 4 => 7 | 5 => 8 | 6 => 4
  | 7 => 4 | 8 => 5 | 9 => 22 | 10 => 15 | 11 => 12 | 12 => 17 | 13 => 16
  | 14 => 16 | 15 => 17 | 16 => 14 | 17 => 15 | 18 => 23 | 19 => 0 | 20 => 0
  | 21 => 27 | 22 => 24 | 23 => 25 | 24 => 26 | 25 => 23 | 26 => 24 | _ => 21

def predFin {k : ℕ} (j : Fin k) (hj : j.val ≠ 0) : Fin k :=
  ⟨j.val - 1, by have hjlt := j.isLt; omega⟩

def succFin {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) : Fin k :=
  ⟨j.val + 1, hj⟩

/-- The non-internal neighbor of local vertex `1`. -/
def leftOther1 {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val = 0 then (j, (2 : Fin 28)) else (predFin j h, (19 : Fin 28))

/-- The non-internal neighbor of local vertex `2`. -/
def leftOther2 {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val = 0 then (j, (1 : Fin 28)) else (predFin j h, (20 : Fin 28))

/-- The non-internal neighbor of local vertex `19`. -/
def rightOther19 {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val + 1 = k then (j, (20 : Fin 28))
  else (succFin j (by have hjlt := j.isLt; omega), (1 : Fin 28))

/-- The non-internal neighbor of local vertex `20`. -/
def rightOther20 {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val + 1 = k then (j, (19 : Fin 28))
  else (succFin j (by have hjlt := j.isLt; omega), (2 : Fin 28))

/-- First neighbor: always internal and inside the same block. -/
def neighborA {k : ℕ} (x : TFV k) : TFV k := (x.1, baseN1 x.2)

/-- Second neighbor: internal away from ports, and the port/join edge at ports. -/
def neighborB {k : ℕ} (x : TFV k) : TFV k :=
  if x.2 = 1 then leftOther1 x.1
  else if x.2 = 2 then leftOther2 x.1
  else if x.2 = 19 then rightOther19 x.1
  else if x.2 = 20 then rightOther20 x.1
  else (x.1, baseN2 x.2)

/-- Adjacency in the explicit witness.  The graph is symmetric because the two
neighbor functions are mutually inverse in the sense proved in `Graph.lean`. -/
def adj0 {k : ℕ} (x y : TFV k) : Prop := y = neighborA x ∨ y = neighborB x

/-- Odd component labels: the long thirteen-cycle and short five-cycle in each
block, plus the two outer end cycles. -/
abbrev OddLabel (k : ℕ) := Fin k ⊕ (Fin k ⊕ (Unit ⊕ Unit))

def oddLong (j : Fin k) : OddLabel k := Sum.inl j
def oddShort (j : Fin k) : OddLabel k := Sum.inr (Sum.inl j)
def oddLeftEnd : OddLabel k := Sum.inr (Sum.inr (Sum.inl ()))
def oddRightEnd : OddLabel k := Sum.inr (Sum.inr (Sum.inr ()))

abbrev Label (k : ℕ) := OddLabel k ⊕ Fin (k - 1)

/-- The label of a vertex on a left port path. -/
def leftLabel (j : Fin k) : Label k :=
  if h : j.val = 0 then Sum.inl oddLeftEnd
  else Sum.inr ⟨j.val - 1, by have hj := j.isLt; omega⟩

/-- The label of a vertex on a right port path. -/
def rightLabel (j : Fin k) : Label k :=
  if h : j.val + 1 = k then Sum.inl oddRightEnd
  else Sum.inr ⟨j.val, by have hj := j.isLt; omega⟩

/-- The local vertices of the four witness paths, in path order. -/
def longLocals : List ℕ := [0, 5, 8, 3, 27, 21, 26, 24, 22, 9, 14, 16, 13]
def shortLocals : List ℕ := [10, 11, 12, 17, 15]
def leftLocals : List ℕ := [1, 6, 4, 7, 2]
def rightLocals : List ℕ := [19, 18, 23, 25, 20]

/-- Every vertex is assigned to the cycle/join component containing it. -/
def label (k : ℕ) (x : TFV k) : Label k :=
  if x.2.val ∈ longLocals then Sum.inl (oddLong x.1)
  else if x.2.val ∈ shortLocals then Sum.inl (oddShort x.1)
  else if x.2.val ∈ leftLocals then leftLabel x.1
  else rightLabel x.1

/-- The block-local product equivalence.  Its value is exactly the chain label
`local + 28 * block`. -/
def blockEquiv (k : ℕ) : TFV k ≃ Fin (28 * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 28))

theorem blockEquiv_val (k : ℕ) (j : Fin k) (l : Fin 28) :
    (blockEquiv k (j, l)).val = l.val + 28 * j.val := rfl

/-- The successor block belonging to join `q`. -/
def joinSuccBlock {k : ℕ} (q : Fin (k - 1)) : Fin k :=
  ⟨q.val + 1, by have hq := q.isLt; omega⟩

/-- The predecessor block belonging to join `q`. -/
def joinPredBlock {k : ℕ} (q : Fin (k - 1)) : Fin k :=
  ⟨q.val, by have hq := q.isLt; omega⟩

end TwoFactor
end AllieSpec
