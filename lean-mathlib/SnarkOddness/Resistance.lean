import SnarkOddness.GraphCore

namespace SnarkOddness
namespace Resistance

open GraphCore

abbrev Color := Fin 4
abbrev Coloring := Edge → Color

def touches (e f : Edge) : Bool :=
  decide (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2)

def goodPair (c : Coloring) (e f : Edge) : Bool :=
  !touches e f || decide (e = f ∨ c e = 0 ∨ c f = 0 ∨ c e ≠ c f)

def proper (es : List Edge) (c : Coloring) : Bool :=
  es.all fun e => es.all (goodPair c e)

theorem goodPair_of_proper {es : List Edge} {c : Coloring} (h : proper es c = true)
    {e f : Edge} (he : e ∈ es) (hf : f ∈ es) : goodPair c e f = true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp h e he) f hf

def nonzeroColors : List Color := [1, 2, 3]

theorem mem_nonzeroColors (c : Color) (h : c ≠ 0) : c ∈ nonzeroColors := by
  have hv := c.isLt
  have hc (n : Color) (hi : c.val = n.val) : c = n := Fin.ext hi
  have cases : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
  rcases cases with h0 | h1 | h2 | h3
  · exact False.elim (h (hc 0 h0))
  · simp [nonzeroColors, hc 1 h1]
  · simp [nonzeroColors, hc 2 h2]
  · simp [nonzeroColors, hc 3 h3]

def colorableFrom : List Edge → List (Edge × Color) → Bool
  | [], _ => true
  | e :: es, assigned =>
      nonzeroColors.any fun hue =>
        assigned.all (fun (f, other) => !touches e f || decide (e = f ∨ hue ≠ other)) &&
          colorableFrom es ((e, hue) :: assigned)

theorem colorableFrom_complete (allEdges todo : List Edge) (assigned : List (Edge × Color))
    (c : Coloring) (hp : proper allEdges c = true)
    (hn : ∀ e ∈ allEdges, c e ≠ 0)
    (ht : ∀ e ∈ todo, e ∈ allEdges)
    (ha : ∀ p ∈ assigned, p.1 ∈ allEdges ∧ p.2 = c p.1) :
    colorableFrom todo assigned = true := by
  induction todo generalizing assigned with
  | nil => rfl
  | cons e es ih =>
    unfold colorableFrom
    rw [List.any_eq_true]
    have he := ht e (by simp)
    refine ⟨c e, mem_nonzeroColors _ (hn e he), ?_⟩
    rw [Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro p hm
      obtain ⟨hf, hh⟩ := ha p hm
      have pair := goodPair_of_proper hp he hf
      simpa [goodPair, hh, hn e he, hn p.1 hf] using pair
    · apply ih ((e, c e) :: assigned) (fun f hf => ht f (by simp [hf]))
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact ⟨he, rfl⟩
      · exact ha p hm

def fragment : List Edge :=
  [(0,1),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,6),(4,7),(5,7),(5,8),(6,8)]

theorem fragment_not_colorable : colorableFrom fragment [] = false := by decide

def shift (n : Nat) (e : Edge) : Edge := (e.1 + n, e.2 + n)

def fragmentAt (n : Nat) : List Edge := fragment.map (shift n)

theorem proper_fragment_shift {es : List Edge} (c : Coloring) (n : Nat)
    (hp : proper es c = true) (hs : ∀ e ∈ fragment, shift n e ∈ es) :
    proper fragment (fun e => c (shift n e)) = true := by
  apply List.all_eq_true.mpr
  intro e he
  apply List.all_eq_true.mpr
  intro f hf
  have hpair := goodPair_of_proper hp (hs e he) (hs f hf)
  simpa [goodPair, touches, shift, Prod.ext_iff] using hpair

def zeros (es : List Edge) (c : Coloring) : Nat := es.countP (fun e => decide (c e = 0))

theorem zeros_pos_of_zero {es : List Edge} {c : Coloring} {e : Edge}
    (he : e ∈ es) (hz : c e = 0) : 0 < zeros es c := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    unfold zeros
    rw [List.countP_cons]
    rcases List.mem_cons.mp he with rfl | he
    · simp [hz]
    · have h := ih he
      unfold zeros at h
      omega

theorem fragment_cost {es : List Edge} (c : Coloring) (n : Nat)
    (hp : proper es c = true) (hs : ∀ e ∈ fragmentAt n, e ∈ es) :
    1 ≤ zeros (fragmentAt n) c := by
  by_cases h : 1 ≤ zeros (fragmentAt n) c
  · exact h
  exfalso
  have hn (e : Edge) (he : e ∈ fragment) : c (shift n e) ≠ 0 := by
    intro hz
    have hm : shift n e ∈ fragmentAt n := List.mem_map.mpr ⟨e, he, rfl⟩
    have := zeros_pos_of_zero hm hz
    omega
  have hp' := proper_fragment_shift c n hp
    (fun e he => hs _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  have := colorableFrom_complete fragment fragment [] (fun e => c (shift n e))
    hp' hn (fun _ h => h) (by simp)
  rw [fragment_not_colorable] at this
  contradiction

inductive Shape where
  | single | cap | middle | final
  deriving DecidableEq, Repr

def left (s : Shape) : Bool :=
  match s with | .middle | .final => true | _ => false

def right (s : Shape) : Bool :=
  match s with | .middle | .cap => true | _ => false

def leftPort : Edge := (1, 2)
def rightPort : Edge := (19, 20)
def leftStubs : List Edge := [(1,100),(2,101)]
def rightStubs : List Edge := [(19,102),(20,103)]

def leftFragment (s : Shape) : List Edge :=
  if left s then (fragmentAt 0).erase leftPort else fragmentAt 0

def rightFragment (s : Shape) : List Edge :=
  if right s then (fragmentAt 18).erase rightPort else fragmentAt 18

def internalEdges (s : Shape) : List Edge :=
  leftFragment s ++ fragmentAt 9 ++ rightFragment s ++
    [(0,13),(9,22),(4,18),(3,27),(12,27),(21,27)]

def localEdges (s : Shape) : List Edge :=
  internalEdges s ++ (if left s then leftStubs else []) ++ (if right s then rightStubs else [])

def localCost (s : Shape) (c : Coloring) : Nat :=
  zeros (internalEdges s) c + (if left s then zeros leftStubs c else 0)

def minimumCost (s : Shape) : Nat :=
  match s with | .single => 3 | .cap => 2 | .middle => 1 | .final => 2

theorem local_lower (s : Shape) (c : Coloring) (hp : proper (localEdges s) c = true) :
    minimumCost s ≤ localCost s c := by
  have hm : 1 ≤ zeros (fragmentAt 9) c :=
    fragment_cost c 9 hp (by intro e he; simp [localEdges, internalEdges, he])
  have hl (h : left s = false) : 1 ≤ zeros (leftFragment s) c := by
    simp only [leftFragment, h, Bool.false_eq_true, ite_false]
    exact fragment_cost c 0 hp (by intro e he; simp [localEdges, internalEdges, leftFragment, h, he])
  have hr (h : right s = false) : 1 ≤ zeros (rightFragment s) c := by
    simp only [rightFragment, h, Bool.false_eq_true, ite_false]
    exact fragment_cost c 18 hp (by intro e he; simp [localEdges, internalEdges, rightFragment, h, he])
  cases s <;>
    simp only [minimumCost, localCost, internalEdges, zeros, List.countP_append] at *
  · have h₁ := hl rfl
    have h₂ := hr rfl
    omega
  · have h₁ := hl rfl
    omega
  · omega
  · have h₂ := hr rfl
    omega

def colorTable (s : Shape) : List Color :=
  match s with
  | .single =>
    [0,1,3,2,2,1,1,1,2,3,2,3,1,2,2,3,3,0,1,1,3,1,3,2,1,2,0,2,3,1,2,1,2,3,1,3,2,3,3,3,2,1]
  | .cap =>
    [0,1,3,2,2,1,1,1,2,3,2,3,1,2,2,3,3,0,1,1,3,1,3,2,1,2,2,3,1,2,1,2,3,1,3,2,3,3,3,2,1,3,2]
  | .middle =>
    [1,2,2,3,1,2,1,2,3,1,3,1,3,2,3,1,3,2,2,1,2,0,1,1,2,3,3,2,1,1,3,1,3,2,3,2,3,1,3,2,3,2,2,1]
  | .final =>
    [1,2,2,3,1,2,1,2,3,1,3,0,1,3,2,2,1,1,1,2,3,2,3,1,2,2,3,3,0,1,1,3,1,3,2,3,2,3,1,3,2,3,2]

def template (s : Shape) (e : Edge) : Color :=
  (((localEdges s).zip (colorTable s)).find? (fun p => p.1 == e)).map Prod.snd |>.getD 0

theorem template_proper (s : Shape) : proper (localEdges s) (template s) = true := by
  cases s <;> decide

theorem template_cost (s : Shape) : localCost s (template s) = minimumCost s := by
  cases s <;> decide

abbrev PortColors := Color × Color

def incoming (c : Coloring) : PortColors := (c (1, 100), c (2, 101))
def outgoing (c : Coloring) : PortColors := (c (19, 102), c (20, 103))

theorem cap_outgoing : outgoing (template .cap) = (3, 2) := by decide
theorem middle_incoming : incoming (template .middle) = (3, 2) := by decide
theorem middle_outgoing : outgoing (template .middle) = (2, 1) := by decide
theorem final_incoming : incoming (template .final) = (3, 2) := by decide

def turn (c : Color) : Color :=
  if c = 0 then 0 else if c = 1 then 3 else if c = 2 then 1 else 2

theorem turn_eq_iff (a b : Color) : turn a = turn b ↔ a = b := by
  revert a b
  decide

theorem turn_eq_zero (a : Color) : turn a = 0 ↔ a = 0 := turn_eq_iff a 0

def turnPair (p : PortColors) : PortColors := (turn p.1, turn p.2)

theorem turnPair_inj {p q : PortColors} : turnPair p = turnPair q ↔ p = q := by
  simp [turnPair, Prod.ext_iff, turn_eq_iff]

abbrev Row := Shape × Coloring

def turnRow (row : Row) : Row := (row.1, fun e => turn (row.2 e))

theorem proper_turn (es : List Edge) (c : Coloring) :
    proper es (fun e => turn (c e)) = proper es c := by
  unfold proper
  apply congrArg (fun p => es.all p)
  funext e
  apply congrArg (fun p => es.all p)
  funext f
  simp [goodPair, turn_eq_zero, turn_eq_iff]

theorem zeros_turn (es : List Edge) (c : Coloring) :
    zeros es (fun e => turn (c e)) = zeros es c := by
  unfold zeros
  apply congrArg (fun p => es.countP p)
  funext e
  simp [turn_eq_zero]

theorem localCost_turn (s : Shape) (c : Coloring) :
    localCost s (fun e => turn (c e)) = localCost s c := by
  simp [localCost, zeros_turn]

/-- Adjacent rows refer to the same two connecting edges, in endpoint order. -/
def validAfter : Option PortColors → List Row → Prop
  | _, [] => True
  | prior, (s, c) :: rows =>
    proper (localEdges s) c = true ∧
      (match prior with | none => True | some p => incoming c = p) ∧
      validAfter (some (outgoing c)) rows

theorem validAfter_turn (prior : Option PortColors) (rows : List Row)
    (h : validAfter prior rows) : validAfter (prior.map turnPair) (rows.map turnRow) := by
  induction rows generalizing prior with
  | nil => trivial
  | cons row rest ih =>
    rcases row with ⟨s, c⟩
    rcases h with ⟨hp, hm, hr⟩
    refine ⟨by simpa [turnRow, proper_turn] using hp, ?_, ?_⟩
    · cases prior with
      | none => trivial
      | some p =>
        change incoming c = p at hm
        change turnPair (incoming c) = turnPair p
        rw [hm]
    · exact ih (some (outgoing c)) hr

def totalCost : List Row → Nat
  | [] => 0
  | (s, c) :: rest => localCost s c + totalCost rest

theorem totalCost_turn (rows : List Row) : totalCost (rows.map turnRow) = totalCost rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases row
    simp [totalCost, turnRow, localCost_turn, ih]

def required : List Shape → Nat
  | [] => 0
  | s :: rest => minimumCost s + required rest

theorem totalCost_lower (prior : Option PortColors) (rows : List Row)
    (h : validAfter prior rows) : required (rows.map Prod.fst) ≤ totalCost rows := by
  induction rows generalizing prior with
  | nil => exact Nat.le_refl 0
  | cons row rest ih =>
    rcases row with ⟨s, c⟩
    exact Nat.add_le_add (local_lower s c h.1) (ih (some (outgoing c)) h.2.2)

def shapeTail : Nat → List Shape
  | 0 => [.final]
  | n + 1 => .middle :: shapeTail n

def colorTail : Nat → List Row
  | 0 => [(.final, template .final)]
  | n + 1 => (.middle, template .middle) :: (colorTail n).map turnRow

theorem colorTail_shape (n : Nat) : (colorTail n).map Prod.fst = shapeTail n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [colorTail, shapeTail, List.map_map, Function.comp_def, turnRow, ih]

theorem colorTail_valid (n : Nat) : validAfter (some (3, 2)) (colorTail n) := by
  induction n with
  | zero => exact ⟨template_proper .final, final_incoming, trivial⟩
  | succ n ih =>
    refine ⟨template_proper .middle, middle_incoming, ?_⟩
    rw [middle_outgoing]
    exact validAfter_turn (some (3, 2)) (colorTail n) ih

theorem required_tail (n : Nat) : required (shapeTail n) = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [shapeTail, required, minimumCost, ih]
    omega

theorem colorTail_cost (n : Nat) : totalCost (colorTail n) = n + 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [colorTail, totalCost, totalCost_turn, template_cost, minimumCost, ih]
    omega

def chainShapes : Nat → List Shape
  | 0 => []
  | 1 => [.single]
  | n + 2 => .cap :: shapeTail n

/-- The exact edge-deletion resistance of the ordered Petersen-block chain. Each
connecting edge is represented by its two agreed half-edge colors and is charged
once at its left port; all other edges are charged at their unique block. -/
theorem chain_resistance_exact (k : Nat) (hk : 0 < k) :
    (∀ rows, rows.map Prod.fst = chainShapes k →
      validAfter none rows → k + 2 ≤ totalCost rows) ∧
    (∃ rows, rows.map Prod.fst = chainShapes k ∧
      validAfter none rows ∧ totalCost rows = k + 2) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      constructor
      · intro rows hs hv
        have h := totalCost_lower none rows hv
        simpa [hs, chainShapes, required, minimumCost] using h
      · exact ⟨[(.single, template .single)], rfl,
          ⟨template_proper .single, trivial, trivial⟩, by decide⟩
    | succ n =>
      constructor
      · intro rows hs hv
        have h := totalCost_lower none rows hv
        simp [hs, chainShapes, required, minimumCost, required_tail] at h
        omega
      · refine ⟨(.cap, template .cap) :: colorTail n, ?_, ?_, ?_⟩
        · simp [chainShapes, colorTail_shape]
        · refine ⟨template_proper .cap, trivial, ?_⟩
          rw [cap_outgoing]
          exact colorTail_valid n
        · simp only [totalCost, template_cost, minimumCost, colorTail_cost]
          omega

end Resistance
end SnarkOddness
