import AllieSpec.EvenFactor.ListFacts
import AllieSpec.EvenFactor.GraphEdges
import SnarkOddness.FragmentOddness
import AllieSpec.Chain

/-! # The restored 28-vertex block has at least four odd components. -/

namespace AllieSpec
namespace EvenFactor

open SnarkOddness Connectivity GraphCore FragmentOddness

theorem hEdges_fit28 : ∀ e ∈ hEdges, e.1 < 28 ∧ e.2 < 28 := by
  decide

theorem fragment_fit9 : ∀ e ∈ Resistance.fragment, e.1 < 9 ∧ e.2 < 9 := by
  decide

theorem fragment_filter_fit9 (selected : Edge → Bool) :
    ∀ e ∈ Resistance.fragment.filter selected, e.1 < 9 ∧ e.2 < 9 := by
  intro e he
  exact fragment_fit9 e (List.mem_filter.mp he).1

theorem exists_mem_of_countP_pos {p : Nat → Bool} {xs : List Nat}
    (h : 0 < xs.countP p) : ∃ x ∈ xs, p x = true := by
  by_contra hnone
  have hzero : xs.countP p = 0 := by
    rw [List.countP_eq_zero]
    intro x hx hp
    exact hnone ⟨x, hx, hp⟩
  omega

theorem fragmentActive_lt {s : TerminalState} {u : Nat}
    (h : fragmentActive s u = true) : u < 9 := by
  cases s <;> simp [fragmentActive] at h <;> omega

/-- Extract the odd closed component certified by `fragment_closed_odd_lower`. -/
theorem fragment_certificate_rep (s : TerminalState) (selected : Edge → Bool)
    (hadm : admissible s (Resistance.fragment.filter selected) = true) :
    ∃ r, r < 9 ∧ componentLabels (Resistance.fragment.filter selected) r = r ∧
      oddComponent (Resistance.fragment.filter selected) (List.range 9) r ∧
      ∀ u, fragmentActive s u = true →
        ¬ Connected (Resistance.fragment.filter selected) r u := by
  let edges := Resistance.fragment.filter selected
  have hvalid : ∀ e ∈ edges, e.1 < 9 ∧ e.2 < 9 := fragment_filter_fit9 selected
  have hcost := fragment_closed_odd_lower s selected hadm
  have hconn := closedCost_connected 9 edges (fragmentActive s) hvalid
  rw [hconn] at hcost
  obtain ⟨r, hr, hprop⟩ := exists_mem_of_countP_pos (xs := List.range 9) (p := fun v =>
      decide (componentLabels edges v = v) &&
      decide (oddComponent edges (List.range 9) v) &&
      !((List.range 9).any (fun u => fragmentActive s u && decide (componentLabels edges u = v)))) hcost
  refine ⟨r, List.mem_range.mp hr, ?_, ?_, ?_⟩
  · have hboth := (Bool.and_eq_true _ _).mp hprop
    have hrootodd := (Bool.and_eq_true _ _).mp hboth.1
    exact of_decide_eq_true hrootodd.1
  · have hboth := (Bool.and_eq_true _ _).mp hprop
    have hrootodd := (Bool.and_eq_true _ _).mp hboth.1
    exact of_decide_eq_true hrootodd.2
  · have hboth := (Bool.and_eq_true _ _).mp hprop
    have hnotany_bool : ((List.range 9).any fun u =>
        fragmentActive s u && decide (componentLabels edges u = r)) = false := by
      simpa using hboth.2
    intro u hu hc
    have hult : u < 9 := fragmentActive_lt hu
    have hlab : componentLabels edges u = r := by
      have hsame := Connected.same_label (componentLabels_respects edges) hc
      have hroot : componentLabels edges r = r := by
        have hbb := (Bool.and_eq_true _ _).mp hprop
        have hrootodd := (Bool.and_eq_true _ _).mp hbb.1
        exact of_decide_eq_true hrootodd.1
      rw [hroot] at hsame
      exact hsame.symm
    have hany : ((List.range 9).any fun u' =>
        fragmentActive s u' && decide (componentLabels edges u' = r)) = true := by
      rw [List.any_eq_true]
      exact ⟨u, List.mem_range.mpr hult, by simp [hu, hlab]⟩
    rw [hany] at hnotany_bool
    contradiction


/-- Numeric value of a Boolean boundary bit. -/
def boolBit (b : Bool) : Nat := if b then 1 else 0

/-- Selection of fragment edges induced by a block-edge selection at offset `o`. -/
def fragSelect (o : Nat) (select : Edge → Bool) : Edge → Bool :=
  fun e => select (Resistance.shift o e)

/-- The nine vertices of the fragment copy at offset `o`. -/
def fragVertices (o : Nat) : List Nat := (List.range 9).map fun x => x + o

def terminalStateOf (x y z : Bool) : TerminalState :=
  if x then
    (if y then TerminalState.xy else if z then TerminalState.xz else TerminalState.none)
  else
    (if y then (if z then TerminalState.yz else TerminalState.none) else TerminalState.none)

theorem terminal_degree_of_parity {d : Nat} {x : Bool} (hd : d ≤ 2)
    (hp : (d + boolBit x) % 2 = 0) :
    (if x then d = 1 else d = 0 ∨ d = 2) := by
  cases x <;> simp [boolBit] at hp ⊢ <;> omega

theorem closed_degree_of_even {d : Nat} (hd : d ≤ 3) (hp : d % 2 = 0) :
    d = 0 ∨ d = 2 := by
  omega

theorem degree_filter_le (edges : List Edge) (select : Edge → Bool) (v : Nat) :
    FragmentOddness.degree (edges.filter select) v ≤ FragmentOddness.degree edges v := by
  exact List.Sublist.countP_le (p := fun (e : Edge) => decide (e.1 = v ∨ e.2 = v)) List.filter_sublist

theorem fragcap2 (select : Edge → Bool) (v : Nat)
    (hfull : FragmentOddness.degree Resistance.fragment v = 2) :
    FragmentOddness.degree (Resistance.fragment.filter select) v ≤ 2 := by
  have h := degree_filter_le Resistance.fragment select v
  omega

theorem fragcap3 (select : Edge → Bool) (v : Nat)
    (hfull : FragmentOddness.degree Resistance.fragment v = 3) :
    FragmentOddness.degree (Resistance.fragment.filter select) v ≤ 3 := by
  have h := degree_filter_le Resistance.fragment select v
  omega

theorem admissible_of_vertex_props (select : Edge → Bool) (s : TerminalState)
    (h : ∀ v, v < 9 →
      (if fragmentActive s v then FragmentOddness.degree (Resistance.fragment.filter select) v = 1
        else FragmentOddness.degree (Resistance.fragment.filter select) v = 0 ∨
          FragmentOddness.degree (Resistance.fragment.filter select) v = 2)) :
    admissible s (Resistance.fragment.filter select) = true := by
  unfold admissible
  apply List.all_eq_true.mpr
  intro v hv
  have hvlt : v < 9 := List.mem_range.mp hv
  have hvprop := h v hvlt
  by_cases ha : fragmentActive s v = true
  · simp [ha] at hvprop ⊢
    exact hvprop
  · have hafalse : fragmentActive s v = false := Bool.eq_false_iff.mpr ha
    simp [hafalse] at hvprop ⊢
    exact hvprop

/-- If the internal degree parities match the three boundary bits and the boundary
cut is even, the fragment has one of the four admissible terminal states. -/
theorem fragment_admissible_of_activity (select : Edge → Bool) (x y z : Bool)
    (h0 : (FragmentOddness.degree (Resistance.fragment.filter select) 0 + boolBit x) % 2 = 0)
    (h3 : (FragmentOddness.degree (Resistance.fragment.filter select) 3 + boolBit y) % 2 = 0)
    (h4 : (FragmentOddness.degree (Resistance.fragment.filter select) 4 + boolBit z) % 2 = 0)
    (h1 : FragmentOddness.degree (Resistance.fragment.filter select) 1 % 2 = 0)
    (h2 : FragmentOddness.degree (Resistance.fragment.filter select) 2 % 2 = 0)
    (h5 : FragmentOddness.degree (Resistance.fragment.filter select) 5 % 2 = 0)
    (h6 : FragmentOddness.degree (Resistance.fragment.filter select) 6 % 2 = 0)
    (h7 : FragmentOddness.degree (Resistance.fragment.filter select) 7 % 2 = 0)
    (h8 : FragmentOddness.degree (Resistance.fragment.filter select) 8 % 2 = 0)
    (hcut : (boolBit x + boolBit y + boolBit z) % 2 = 0) :
    ∃ s, admissible s (Resistance.fragment.filter select) = true ∧
      fragmentActive s 0 = x ∧ fragmentActive s 3 = y ∧ fragmentActive s 4 = z := by
  have prop0 := terminal_degree_of_parity (x := x) (fragcap2 select 0 (by decide)) h0
  have prop3 := terminal_degree_of_parity (x := y) (fragcap2 select 3 (by decide)) h3
  have prop4 := terminal_degree_of_parity (x := z) (fragcap2 select 4 (by decide)) h4
  have prop1 := closed_degree_of_even (fragcap3 select 1 (by decide)) h1
  have prop2 := closed_degree_of_even (fragcap3 select 2 (by decide)) h2
  have prop5 := closed_degree_of_even (fragcap3 select 5 (by decide)) h5
  have prop6 := closed_degree_of_even (fragcap3 select 6 (by decide)) h6
  have prop7 := closed_degree_of_even (fragcap3 select 7 (by decide)) h7
  have prop8 := closed_degree_of_even (fragcap3 select 8 (by decide)) h8
  refine ⟨terminalStateOf x y z, ?_⟩
  cases x <;> cases y <;> cases z <;> simp [boolBit] at hcut <;>
    simp [terminalStateOf] at prop0 prop3 prop4 ⊢
  all_goals
    constructor
    · apply admissible_of_vertex_props
      intro v hv
      interval_cases v <;> simp [fragmentActive]
      all_goals
        first
          | exact prop0
          | exact prop1
          | exact prop2
          | exact prop3
          | exact prop4
          | exact prop5
          | exact prop6
          | exact prop7
          | exact prop8
    · simp [fragmentActive]

theorem fragVertices_mem_lt {o v : Nat} (ho : o = 0 ∨ o = 9 ∨ o = 18)
    (hv : v ∈ fragVertices o) : v < 28 := by
  unfold fragVertices at hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
  have hxlt : x < 9 := List.mem_range.mp hx
  rcases ho with rfl | rfl | rfl <;> omega

theorem fragVertices_nodup (o : Nat) : (fragVertices o).Nodup := by
  unfold fragVertices
  apply List.Nodup.map _ List.nodup_range
  intro a b hab
  exact Nat.add_right_cancel hab

theorem hEdges_no_loop_bool : hEdges.all (fun e => decide (e.1 ≠ e.2)) = true := by
  decide

theorem hEdges_filtered_no_loop (select : Edge → Bool) :
    ∀ e ∈ hEdges.filter select, e.1 ≠ e.2 := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hEdges_no_loop_bool e (List.mem_filter.mp he).1)


/-- Boolean membership in the vertex interval of the fragment copy at offset `o`. -/
def inFrag (o x : Nat) : Bool := decide (o ≤ x ∧ x < o + 9)

/-- Arithmetic form of lying outside that fragment interval. -/
def outsideVertex (o x : Nat) : Prop := ¬ (o ≤ x ∧ x < o + 9)

/-- Both endpoints of an edge lie outside the fragment interval. -/
def outsideFrag (o : Nat) (e : Edge) : Prop := outsideVertex o e.1 ∧ outsideVertex o e.2

instance (o x : Nat) : Decidable (outsideVertex o x) := by
  unfold outsideVertex
  infer_instance

instance (o : Nat) (e : Edge) : Decidable (outsideFrag o e) := by
  unfold outsideFrag
  infer_instance

theorem outsideVertex_not_inFrag {o u : Nat} (hu : outsideVertex o u) :
    inFrag o u = false := by
  simp [inFrag, outsideVertex] at hu ⊢
  exact hu

/-- The selected edges of the fragment copy at offset `o`, in block coordinates. -/
def shiftedFrag (o : Nat) (select : Edge → Bool) : List Edge :=
  (Resistance.fragment.filter (fragSelect o select)).map (Resistance.shift o)

theorem shifted_inside (o : Nat) (select : Edge → Bool) :
    ∀ e ∈ shiftedFrag o select, inFrag o e.1 = true ∧ inFrag o e.2 = true := by
  intro e he
  unfold shiftedFrag at he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  have hf_frag : f ∈ Resistance.fragment := (List.mem_filter.mp hf).1
  have hb := fragment_fit9 f hf_frag
  rcases f with ⟨a,b⟩
  simp [Resistance.shift, inFrag] at hb ⊢
  constructor <;> omega

theorem shifted_sealed (o : Nat) (select : Edge → Bool) :
    sealed (shiftedFrag o select) (inFrag o) := by
  intro e he
  have hb := shifted_inside o select e he
  simp [hb]

theorem shifted_subset_block (o : Nat) (select : Edge → Bool)
    (hshift : ∀ f ∈ Resistance.fragment, Resistance.shift o f ∈ hEdges) :
    shiftedFrag o select ⊆ hEdges.filter select := by
  intro e he
  unfold shiftedFrag at he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  obtain ⟨hffrag, hfsel⟩ := List.mem_filter.mp hf
  apply List.mem_filter.mpr
  constructor
  · exact hshift f hffrag
  · exact hfsel

theorem fragmentAt_mem_to_shifted (o : Nat) (select : Edge → Bool) (e : Edge)
    (hefrag : e ∈ Resistance.fragmentAt o) (heblock : e ∈ hEdges.filter select) :
    e ∈ shiftedFrag o select := by
  unfold Resistance.fragmentAt at hefrag
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hefrag
  apply List.mem_map.mpr
  refine ⟨f, ?_, rfl⟩
  apply List.mem_filter.mpr
  constructor
  · exact hf
  · exact (List.mem_filter.mp heblock).2

theorem shifted_connected_iff (o r u : Nat) (select : Edge → Bool) :
    Connected (shiftedFrag o select) (r + o) (u + o) ↔
      Connected (Resistance.fragment.filter (fragSelect o select)) r u := by
  unfold shiftedFrag Resistance.shift
  exact connected_map_iff (Resistance.fragment.filter (fragSelect o select))
    (fun n => n + o) (fun n => n - o) (fun n => Nat.add_sub_cancel n o) r u

/-- The fragment component size, first computed over nine local vertices, is unchanged
when regarded inside the 28-vertex block. -/
theorem shifted_componentSize_range28 (o r : Nat) (select : Edge → Bool)
    (hr : r < 9)
    (hverts : (List.range 28).filter (inFrag o) = fragVertices o) :
    componentSize (shiftedFrag o select) (List.range 28) (r + o) =
      componentSize (Resistance.fragment.filter (fragSelect o select)) (List.range 9) r := by
  have hRinside : inFrag o (r + o) = true := by
    simp [inFrag]
    omega
  have hfilt := componentSize_filter_sealed (shiftedFrag o select) (List.range 28)
    (inFrag o) (shifted_sealed o select) (r + o) hRinside
  have hedgeset : ∀ e, e ∈ (shiftedFrag o select).filter (fun e => inFrag o e.1) ↔
      e ∈ shiftedFrag o select := by
    intro e
    constructor
    · intro he
      exact (List.mem_filter.mp he).1
    · intro he
      exact List.mem_filter.mpr ⟨he, (shifted_inside o select e he).1⟩
  have hcomp_eq := componentSize_of_edgeSet_eq ((List.range 28).filter (inFrag o)) (r + o)
    (es := (shiftedFrag o select).filter (fun e => inFrag o e.1))
    (fs := shiftedFrag o select) hedgeset
  rw [hcomp_eq, hverts] at hfilt
  have hmap : componentSize (shiftedFrag o select) (fragVertices o) (r + o) =
      componentSize (Resistance.fragment.filter (fragSelect o select)) (List.range 9) r := by
    unfold shiftedFrag Resistance.shift fragVertices
    exact componentSize_map (Resistance.fragment.filter (fragSelect o select)) (List.range 9)
      (fun n => n + o) (fun n => n - o) (fun n => Nat.add_sub_cancel n o) r
  rw [hmap] at hfilt
  exact hfilt.symm

/-- Transport one active-terminal-avoiding fragment component into the restored
28-vertex block.  The finite geometric inputs are supplied separately for each of the
three fragment positions. -/
theorem fragment_component_in_block
    (o : Nat) (select : Edge → Bool) (xext yext zext : Edge)
    (s : TerminalState) (r : Nat)
    (hr : r < 9)
    (hodd : oddComponent (Resistance.fragment.filter (fragSelect o select)) (List.range 9) r)
    (havoid : ∀ u, fragmentActive s u = true →
      ¬ Connected (Resistance.fragment.filter (fragSelect o select)) r u)
    (ha0 : fragmentActive s 0 = select xext)
    (ha3 : fragmentActive s 3 = select yext)
    (ha4 : fragmentActive s 4 = select zext)
    (hshift : ∀ f ∈ Resistance.fragment, Resistance.shift o f ∈ hEdges)
    (hclass : ∀ e ∈ hEdges,
      e ∈ Resistance.fragmentAt o ∨ e = xext ∨ e = yext ∨ e = zext ∨ outsideFrag o e)
    (hxori : (xext.1 = 0 + o ∧ outsideVertex o xext.2) ∨
      (xext.2 = 0 + o ∧ outsideVertex o xext.1))
    (hyori : (yext.1 = 3 + o ∧ outsideVertex o yext.2) ∨
      (yext.2 = 3 + o ∧ outsideVertex o yext.1))
    (hzori : (zext.1 = 4 + o ∧ outsideVertex o zext.2) ∨
      (zext.2 = 4 + o ∧ outsideVertex o zext.1))
    (hverts : (List.range 28).filter (inFrag o) = fragVertices o) :
    oddComponent (hEdges.filter select) (List.range 28) (r + o) ∧
      (∀ v, Connected (hEdges.filter select) (r + o) v ↔
        Connected (shiftedFrag o select) (r + o) v) ∧
      (∀ v, Connected (hEdges.filter select) (r + o) v → inFrag o v = true) := by
  let localEdges := Resistance.fragment.filter (fragSelect o select)
  let shifted := shiftedFrag o select
  let block := hEdges.filter select
  let R := r + o
  have hRinside : inFrag o R = true := by
    simp [R, inFrag]
    omega
  have hincludes : shifted ⊆ block := shifted_subset_block o select hshift
  have hsealed : sealed shifted (inFrag o) := shifted_sealed o select
  have hnot_outside (u : Nat) (hu : outsideVertex o u) : ¬ Connected shifted R u := by
    have hubool := outsideVertex_not_inFrag hu
    intro hc
    have hb := hc.stays_in_sealed hsealed
    simp [hRinside, hubool] at hb
  have hnot_terminal (u : Nat) (ext : Edge)
      (ha : fragmentActive s u = select ext)
      (hsel : select ext = true)
      (hcert : fragmentActive s u = true → ¬ Connected localEdges r u) :
      ¬ Connected shifted R (u + o) := by
    intro hc
    have hlocal : Connected localEdges r u := by
      have hmap := shifted_connected_iff o r u select
      exact hmap.mp hc
    have hact : fragmentActive s u = true := by
      rw [ha]
      exact hsel
    exact hcert hact hlocal
  have hnotx (hsel : select xext = true) : ¬ Connected shifted R (0 + o) :=
    hnot_terminal 0 xext ha0 hsel (havoid 0)
  have hnoty (hsel : select yext = true) : ¬ Connected shifted R (3 + o) :=
    hnot_terminal 3 yext ha3 hsel (havoid 3)
  have hnotz (hsel : select zext = true) : ¬ Connected shifted R (4 + o) :=
    hnot_terminal 4 zext ha4 hsel (havoid 4)
  have haway : ∀ e ∈ block, e ∉ shifted →
      ¬ Connected shifted R e.1 ∧ ¬ Connected shifted R e.2 := by
    intro e heblock henot
    have heh : e ∈ hEdges := (List.mem_filter.mp heblock).1
    have hsel : select e = true := (List.mem_filter.mp heblock).2
    rcases hclass e heh with hefrag | hex | hey | hez | hout
    · exact False.elim (henot (fragmentAt_mem_to_shifted o select e hefrag heblock))
    · subst e
      rcases hxori with ⟨hterm, hout⟩ | ⟨hterm, hout⟩
      · constructor
        · simpa [hterm] using hnotx hsel
        · exact hnot_outside xext.2 hout
      · constructor
        · exact hnot_outside xext.1 hout
        · simpa [hterm] using hnotx hsel
    · subst e
      rcases hyori with ⟨hterm, hout⟩ | ⟨hterm, hout⟩
      · constructor
        · simpa [hterm] using hnoty hsel
        · exact hnot_outside yext.2 hout
      · constructor
        · exact hnot_outside yext.1 hout
        · simpa [hterm] using hnoty hsel
    · subst e
      rcases hzori with ⟨hterm, hout⟩ | ⟨hterm, hout⟩
      · constructor
        · simpa [hterm] using hnotz hsel
        · exact hnot_outside zext.2 hout
      · constructor
        · exact hnot_outside zext.1 hout
        · simpa [hterm] using hnotz hsel
    · exact ⟨hnot_outside e.1 hout.1, hnot_outside e.2 hout.2⟩
  have hconn : ∀ v, Connected block R v ↔ Connected shifted R v := by
    intro v
    exact connected_of_no_touch shifted block R v hincludes haway
  have hsize_shift_block :
      componentSize shifted (List.range 28) R = componentSize block (List.range 28) R :=
    componentSize_of_no_touch shifted block (List.range 28) R hincludes haway
  have hsize_shift_local :
      componentSize shifted (List.range 28) R = componentSize localEdges (List.range 9) r :=
    shifted_componentSize_range28 o r select hr hverts
  have hsize_block_local :
      componentSize block (List.range 28) R = componentSize localEdges (List.range 9) r :=
    hsize_shift_block.symm.trans hsize_shift_local
  have hodd_block : oddComponent block (List.range 28) R := by
    unfold oddComponent at hodd ⊢
    rw [hsize_block_local]
    exact hodd
  have hclosed : ∀ v, Connected block R v → inFrag o v = true := by
    intro v hc
    have hs := (hconn v).mp hc
    have hb := hs.stays_in_sealed hsealed
    rw [hRinside] at hb
    exact hb.symm
  exact ⟨hodd_block, hconn, hclosed⟩



theorem fragment_shift_mem_hEdges0 (f : Edge) (hf : f ∈ Resistance.fragment) :
    Resistance.shift 0 f ∈ hEdges := by
  have hb : Resistance.fragment.all (fun e => decide (Resistance.shift 0 e ∈ hEdges)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hb f hf)

theorem fragment_shift_mem_hEdges9 (f : Edge) (hf : f ∈ Resistance.fragment) :
    Resistance.shift 9 f ∈ hEdges := by
  have hb : Resistance.fragment.all (fun e => decide (Resistance.shift 9 e ∈ hEdges)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hb f hf)

theorem fragment_shift_mem_hEdges18 (f : Edge) (hf : f ∈ Resistance.fragment) :
    Resistance.shift 18 f ∈ hEdges := by
  have hb : Resistance.fragment.all (fun e => decide (Resistance.shift 18 e ∈ hEdges)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hb f hf)

theorem hEdges_fragment0_classification (e : Edge) (he : e ∈ hEdges) :
    e ∈ Resistance.fragmentAt 0 ∨ e = (0,13) ∨ e = (3,27) ∨ e = (4,18) ∨ outsideFrag 0 e := by
  have hbcheck : hEdges.all (fun e =>
      (Resistance.fragmentAt 0).contains e ||
      decide (e = (0,13)) || decide (e = (3,27)) || decide (e = (4,18)) ||
        decide (outsideFrag 0 e)) = true := by
    decide
  have hb := List.all_eq_true.mp hbcheck e he
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
  tauto

theorem hEdges_fragment9_classification (e : Edge) (he : e ∈ hEdges) :
    e ∈ Resistance.fragmentAt 9 ∨ e = (9,22) ∨ e = (12,27) ∨ e = (0,13) ∨ outsideFrag 9 e := by
  have hbcheck : hEdges.all (fun e =>
      (Resistance.fragmentAt 9).contains e ||
      decide (e = (9,22)) || decide (e = (12,27)) || decide (e = (0,13)) ||
        decide (outsideFrag 9 e)) = true := by
    decide
  have hb := List.all_eq_true.mp hbcheck e he
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
  tauto

theorem hEdges_fragment18_classification (e : Edge) (he : e ∈ hEdges) :
    e ∈ Resistance.fragmentAt 18 ∨ e = (4,18) ∨ e = (21,27) ∨ e = (9,22) ∨ outsideFrag 18 e := by
  have hbcheck : hEdges.all (fun e =>
      (Resistance.fragmentAt 18).contains e ||
      decide (e = (4,18)) || decide (e = (21,27)) || decide (e = (9,22)) ||
        decide (outsideFrag 18 e)) = true := by
    decide
  have hb := List.all_eq_true.mp hbcheck e he
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
  tauto

theorem frag0_vertices_filter : (List.range 28).filter (inFrag 0) = fragVertices 0 := by
  decide

theorem frag9_vertices_filter : (List.range 28).filter (inFrag 9) = fragVertices 9 := by
  decide

theorem frag18_vertices_filter : (List.range 28).filter (inFrag 18) = fragVertices 18 := by
  decide


/-- The selected restriction of the fragment copy at offset `0` has an admissible
terminal state, with terminal activity given by its three external block edges. -/
theorem fragment0_admissible_in_block (select : Edge → Bool)
    (heven : ∀ v, v < 28 → FragmentOddness.degree (hEdges.filter select) v % 2 = 0) :
    ∃ s, admissible s (Resistance.fragment.filter (fragSelect 0 select)) = true ∧
      fragmentActive s 0 = select (0,13) ∧
      fragmentActive s 3 = select (3,27) ∧
      fragmentActive s 4 = select (4,18) := by
  have hd0 : FragmentOddness.degree (hEdges.filter select) 0 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 0 +
        boolBit (select (0,13)) := by
    unfold FragmentOddness.degree boolBit fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
    omega
  have hd1 : FragmentOddness.degree (hEdges.filter select) 1 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 1 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd2 : FragmentOddness.degree (hEdges.filter select) 2 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 2 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd3 : FragmentOddness.degree (hEdges.filter select) 3 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 3 +
        boolBit (select (3,27)) := by
    unfold FragmentOddness.degree boolBit fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
    omega
  have hd4 : FragmentOddness.degree (hEdges.filter select) 4 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 4 +
        boolBit (select (4,18)) := by
    unfold FragmentOddness.degree boolBit fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
    omega
  have hd5 : FragmentOddness.degree (hEdges.filter select) 5 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 5 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd6 : FragmentOddness.degree (hEdges.filter select) 6 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 6 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd7 : FragmentOddness.degree (hEdges.filter select) 7 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 7 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd8 : FragmentOddness.degree (hEdges.filter select) 8 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 8 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have p0 : (FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 0 +
      boolBit (select (0,13))) % 2 = 0 := by
    have h := heven 0 (by decide)
    rwa [hd0] at h
  have p1 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 1 % 2 = 0 := by
    have h := heven 1 (by decide)
    rwa [hd1] at h
  have p2 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 2 % 2 = 0 := by
    have h := heven 2 (by decide)
    rwa [hd2] at h
  have p3 : (FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 3 +
      boolBit (select (3,27))) % 2 = 0 := by
    have h := heven 3 (by decide)
    rwa [hd3] at h
  have p4 : (FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 4 +
      boolBit (select (4,18))) % 2 = 0 := by
    have h := heven 4 (by decide)
    rwa [hd4] at h
  have p5 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 5 % 2 = 0 := by
    have h := heven 5 (by decide)
    rwa [hd5] at h
  have p6 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 6 % 2 = 0 := by
    have h := heven 6 (by decide)
    rwa [hd6] at h
  have p7 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 7 % 2 = 0 := by
    have h := heven 7 (by decide)
    rwa [hd7] at h
  have p8 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 0 select)) 8 % 2 = 0 := by
    have h := heven 8 (by decide)
    rwa [hd8] at h
  have hdegcut : ∀ v ∈ fragVertices 0,
      CutParity.degree (hEdges.filter select) v % 2 = 0 := by
    intro v hv
    rw [CutParity_degree_eq_countP_incident]
    · exact heven v (fragVertices_mem_lt (Or.inl rfl) hv)
    · exact hEdges_filtered_no_loop select
  have hcuteven := CutParity.every_cut_even (fragVertices 0) (hEdges.filter select)
    (fragVertices_nodup 0) hdegcut
  have hxing : (hEdges.filter select).countP (CutParity.crossing (fragVertices 0)) =
      boolBit (select (0,13)) + boolBit (select (3,27)) + boolBit (select (4,18)) := by
    unfold boolBit fragVertices
    simp [hEdges, CutParity.crossing, List.countP_filter, List.countP_cons]
    omega
  rw [hxing] at hcuteven
  exact fragment_admissible_of_activity (fragSelect 0 select)
    (select (0,13)) (select (3,27)) (select (4,18)) p0 p3 p4 p1 p2 p5 p6 p7 p8 hcuteven


/-- The selected restriction of the fragment copy at offset `9` has an admissible
terminal state, with terminal activity given by its three external block edges. -/
theorem fragment9_admissible_in_block (select : Edge → Bool)
    (heven : ∀ v, v < 28 → FragmentOddness.degree (hEdges.filter select) v % 2 = 0) :
    ∃ s, admissible s (Resistance.fragment.filter (fragSelect 9 select)) = true ∧
      fragmentActive s 0 = select (9,22) ∧
      fragmentActive s 3 = select (12,27) ∧
      fragmentActive s 4 = select (0,13) := by
  have hd0 : FragmentOddness.degree (hEdges.filter select) 9 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 0 +
        boolBit (select (9,22)) := by
    unfold FragmentOddness.degree boolBit fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
    omega
  have hd1 : FragmentOddness.degree (hEdges.filter select) 10 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 1 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd2 : FragmentOddness.degree (hEdges.filter select) 11 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 2 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd3 : FragmentOddness.degree (hEdges.filter select) 12 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 3 +
        boolBit (select (12,27)) := by
    unfold FragmentOddness.degree boolBit fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
    omega
  have hd4 : FragmentOddness.degree (hEdges.filter select) 13 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 4 +
        boolBit (select (0,13)) := by
    unfold FragmentOddness.degree boolBit fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd5 : FragmentOddness.degree (hEdges.filter select) 14 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 5 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd6 : FragmentOddness.degree (hEdges.filter select) 15 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 6 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd7 : FragmentOddness.degree (hEdges.filter select) 16 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 7 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd8 : FragmentOddness.degree (hEdges.filter select) 17 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 8 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have p0 : (FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 0 +
      boolBit (select (9,22))) % 2 = 0 := by
    have h := heven 9 (by decide)
    rwa [hd0] at h
  have p1 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 1 % 2 = 0 := by
    have h := heven 10 (by decide)
    rwa [hd1] at h
  have p2 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 2 % 2 = 0 := by
    have h := heven 11 (by decide)
    rwa [hd2] at h
  have p3 : (FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 3 +
      boolBit (select (12,27))) % 2 = 0 := by
    have h := heven 12 (by decide)
    rwa [hd3] at h
  have p4 : (FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 4 +
      boolBit (select (0,13))) % 2 = 0 := by
    have h := heven 13 (by decide)
    rwa [hd4] at h
  have p5 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 5 % 2 = 0 := by
    have h := heven 14 (by decide)
    rwa [hd5] at h
  have p6 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 6 % 2 = 0 := by
    have h := heven 15 (by decide)
    rwa [hd6] at h
  have p7 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 7 % 2 = 0 := by
    have h := heven 16 (by decide)
    rwa [hd7] at h
  have p8 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 9 select)) 8 % 2 = 0 := by
    have h := heven 17 (by decide)
    rwa [hd8] at h
  have hdegcut : ∀ v ∈ fragVertices 9,
      CutParity.degree (hEdges.filter select) v % 2 = 0 := by
    intro v hv
    rw [CutParity_degree_eq_countP_incident]
    · exact heven v (fragVertices_mem_lt (Or.inr (Or.inl rfl)) hv)
    · exact hEdges_filtered_no_loop select
  have hcuteven := CutParity.every_cut_even (fragVertices 9) (hEdges.filter select)
    (fragVertices_nodup 9) hdegcut
  have hxing : (hEdges.filter select).countP (CutParity.crossing (fragVertices 9)) =
      boolBit (select (9,22)) + boolBit (select (12,27)) + boolBit (select (0,13)) := by
    unfold boolBit fragVertices
    simp [hEdges, CutParity.crossing, List.countP_filter, List.countP_cons]
    omega
  rw [hxing] at hcuteven
  exact fragment_admissible_of_activity (fragSelect 9 select)
    (select (9,22)) (select (12,27)) (select (0,13)) p0 p3 p4 p1 p2 p5 p6 p7 p8 hcuteven


/-- The selected restriction of the fragment copy at offset `18` has an admissible
terminal state, with terminal activity given by its three external block edges. -/
theorem fragment18_admissible_in_block (select : Edge → Bool)
    (heven : ∀ v, v < 28 → FragmentOddness.degree (hEdges.filter select) v % 2 = 0) :
    ∃ s, admissible s (Resistance.fragment.filter (fragSelect 18 select)) = true ∧
      fragmentActive s 0 = select (4,18) ∧
      fragmentActive s 3 = select (21,27) ∧
      fragmentActive s 4 = select (9,22) := by
  have hd0 : FragmentOddness.degree (hEdges.filter select) 18 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 0 +
        boolBit (select (4,18)) := by
    unfold FragmentOddness.degree boolBit fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd1 : FragmentOddness.degree (hEdges.filter select) 19 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 1 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd2 : FragmentOddness.degree (hEdges.filter select) 20 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 2 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd3 : FragmentOddness.degree (hEdges.filter select) 21 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 3 +
        boolBit (select (21,27)) := by
    unfold FragmentOddness.degree boolBit fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
    omega
  have hd4 : FragmentOddness.degree (hEdges.filter select) 22 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 4 +
        boolBit (select (9,22)) := by
    unfold FragmentOddness.degree boolBit fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd5 : FragmentOddness.degree (hEdges.filter select) 23 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 5 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd6 : FragmentOddness.degree (hEdges.filter select) 24 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 6 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd7 : FragmentOddness.degree (hEdges.filter select) 25 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 7 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have hd8 : FragmentOddness.degree (hEdges.filter select) 26 =
      FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 8 := by
    unfold FragmentOddness.degree fragSelect
    simp [hEdges, Resistance.fragment, Resistance.shift, List.countP_filter, List.countP_cons]
  have p0 : (FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 0 +
      boolBit (select (4,18))) % 2 = 0 := by
    have h := heven 18 (by decide)
    rwa [hd0] at h
  have p1 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 1 % 2 = 0 := by
    have h := heven 19 (by decide)
    rwa [hd1] at h
  have p2 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 2 % 2 = 0 := by
    have h := heven 20 (by decide)
    rwa [hd2] at h
  have p3 : (FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 3 +
      boolBit (select (21,27))) % 2 = 0 := by
    have h := heven 21 (by decide)
    rwa [hd3] at h
  have p4 : (FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 4 +
      boolBit (select (9,22))) % 2 = 0 := by
    have h := heven 22 (by decide)
    rwa [hd4] at h
  have p5 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 5 % 2 = 0 := by
    have h := heven 23 (by decide)
    rwa [hd5] at h
  have p6 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 6 % 2 = 0 := by
    have h := heven 24 (by decide)
    rwa [hd6] at h
  have p7 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 7 % 2 = 0 := by
    have h := heven 25 (by decide)
    rwa [hd7] at h
  have p8 : FragmentOddness.degree (Resistance.fragment.filter (fragSelect 18 select)) 8 % 2 = 0 := by
    have h := heven 26 (by decide)
    rwa [hd8] at h
  have hdegcut : ∀ v ∈ fragVertices 18,
      CutParity.degree (hEdges.filter select) v % 2 = 0 := by
    intro v hv
    rw [CutParity_degree_eq_countP_incident]
    · exact heven v (fragVertices_mem_lt (Or.inr (Or.inr rfl)) hv)
    · exact hEdges_filtered_no_loop select
  have hcuteven := CutParity.every_cut_even (fragVertices 18) (hEdges.filter select)
    (fragVertices_nodup 18) hdegcut
  have hxing : (hEdges.filter select).countP (CutParity.crossing (fragVertices 18)) =
      boolBit (select (4,18)) + boolBit (select (21,27)) + boolBit (select (9,22)) := by
    unfold boolBit fragVertices
    simp [hEdges, CutParity.crossing, List.countP_filter, List.countP_cons]
    omega
  rw [hxing] at hcuteven
  exact fragment_admissible_of_activity (fragSelect 18 select)
    (select (4,18)) (select (21,27)) (select (9,22)) p0 p3 p4 p1 p2 p5 p6 p7 p8 hcuteven



theorem hEdges_filter_fit28 (select : Edge → Bool) :
    ∀ e ∈ hEdges.filter select, e.1 < 28 ∧ e.2 < 28 := by
  intro e he
  exact hEdges_fit28 e (List.mem_filter.mp he).1

/-- The finite block lemma: every even-degree selection from the 28-vertex block
has at least four odd connected components. -/
theorem hEdges_even_oddRoots_four (select : Edge → Bool)
    (heven : ∀ v, v < 28 → FragmentOddness.degree (hEdges.filter select) v % 2 = 0) :
    4 ≤ (oddRoots 28 (hEdges.filter select)).length := by
  let block := hEdges.filter select
  obtain ⟨s0, hadm0, ha00, ha03, ha04⟩ := fragment0_admissible_in_block select heven
  obtain ⟨r0, hr0, _hroot0, hodd0, havoid0⟩ :=
    fragment_certificate_rep s0 (fragSelect 0 select) hadm0
  have tr0 := fragment_component_in_block 0 select (0,13) (3,27) (4,18) s0 r0 hr0 hodd0 havoid0
    ha00 ha03 ha04 fragment_shift_mem_hEdges0 hEdges_fragment0_classification
    (by decide) (by decide) (by decide) frag0_vertices_filter
  obtain ⟨s9, hadm9, ha90, ha93, ha94⟩ := fragment9_admissible_in_block select heven
  obtain ⟨r9, hr9, _hroot9, hodd9, havoid9⟩ :=
    fragment_certificate_rep s9 (fragSelect 9 select) hadm9
  have tr9 := fragment_component_in_block 9 select (9,22) (12,27) (0,13) s9 r9 hr9 hodd9 havoid9
    ha90 ha93 ha94 fragment_shift_mem_hEdges9 hEdges_fragment9_classification
    (by decide) (by decide) (by decide) frag9_vertices_filter
  obtain ⟨s18, hadm18, ha180, ha183, ha184⟩ := fragment18_admissible_in_block select heven
  obtain ⟨r18, hr18, _hroot18, hodd18, havoid18⟩ :=
    fragment_certificate_rep s18 (fragSelect 18 select) hadm18
  have tr18 := fragment_component_in_block 18 select (4,18) (21,27) (9,22) s18 r18 hr18 hodd18 havoid18
    ha180 ha183 ha184 fragment_shift_mem_hEdges18 hEdges_fragment18_classification
    (by decide) (by decide) (by decide) frag18_vertices_filter
  let R0 := r0 + 0
  let R9 := r9 + 9
  let R18 := r18 + 18
  have hin0 : inFrag 0 R0 = true := by
    simp [R0, inFrag]
    omega
  have hin9 : inFrag 9 R9 = true := by
    simp [R9, inFrag]
    omega
  have hin18 : inFrag 18 R18 = true := by
    simp [R18, inFrag]
    omega
  have hd09 : ¬ Connected block R0 R9 := by
    intro hc
    have hbad : inFrag 0 R9 = true := tr0.2.2 R9 hc
    simp [R9, inFrag] at hbad
  have hd018 : ¬ Connected block R0 R18 := by
    intro hc
    have hbad : inFrag 0 R18 = true := tr0.2.2 R18 hc
    simp [R18, inFrag] at hbad
    omega
  have hd918 : ¬ Connected block R9 R18 := by
    intro hc
    have hbad : inFrag 9 R18 = true := tr9.2.2 R18 hc
    simp [R18, inFrag] at hbad
  have hpw : [R0, R9, R18].Pairwise (fun u v => ¬ Connected block u v) := by
    apply List.Pairwise.cons
    · intro x hx
      rcases (List.mem_cons.mp hx) with rfl | hxlast
      · exact hd09
      · have : x = R18 := by simpa using hxlast
        subst x
        exact hd018
    · apply List.Pairwise.cons
      · intro x hx
        have : x = R18 := by simpa using hx
        subst x
        exact hd918
      · apply List.Pairwise.cons
        · intro x hx
          simp at hx
        · exact List.Pairwise.nil
  have hodds : ∀ v ∈ [R0, R9, R18],
      v < 28 ∧ oddComponent block (List.range 28) v := by
    intro v hv
    have hr0lt : R0 < 28 := by simp [R0]; omega
    have hr9lt : R9 < 28 := by simp [R9]; omega
    have hr18lt : R18 < 28 := by simp [R18]; omega
    rcases (List.mem_cons.mp hv) with rfl | hvrest
    · exact ⟨hr0lt, tr0.1⟩
    rcases (List.mem_cons.mp hvrest) with rfl | hvlast
    · exact ⟨hr9lt, tr9.1⟩
    have : v = R18 := by simpa using hvlast
    subst v
    exact ⟨hr18lt, tr18.1⟩
  exact OddCountParity.four_odd_components_of_three 28 block (by decide)
    (hEdges_filter_fit28 select) [R0, R9, R18] (by simp) hpw hodds


end EvenFactor
end AllieSpec
