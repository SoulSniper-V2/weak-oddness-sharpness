import AllieSpec.Chain
import SnarkOddness.Resistance

/-! # Lower bound for the resistance of the chain graph.

This file is owned by the `resistance` task. It bridges the finite legacy
punctured-Petersen obstruction to the Mathlib `SimpleGraph` model. -/

namespace AllieSpec
namespace ResistanceProof

open SimpleGraph
open SnarkOddness.Resistance

/-- Every edge in the block edge list is oriented increasingly. -/
theorem hEdge_lt {e : ℕ × ℕ} (he : e ∈ hEdges) : e.1 < e.2 := by
  have h : hEdges.all (fun e => decide (e.1 < e.2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

/-- Both endpoints of every block edge fit in one 28-vertex block. -/
theorem hEdge_bounds {e : ℕ × ℕ} (he : e ∈ hEdges) : e.1 < 28 ∧ e.2 < 28 := by
  have h : hEdges.all (fun e => decide (e.1 < 28 ∧ e.2 < 28)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

/-- The three shifts of the punctured Petersen fragment occur in the block edge list. -/
theorem shifted_fragment_mem_hEdges {o : ℕ} (ho : o = 0 ∨ o = 9 ∨ o = 18)
    {e : ℕ × ℕ} (he : e ∈ fragment) : (e.1 + o, e.2 + o) ∈ hEdges := by
  have hall : ((fragmentAt 0) ++ (fragmentAt 9) ++ (fragmentAt 18)).all
      (fun x => decide (x ∈ hEdges)) = true := by decide +kernel
  have hm : (e.1 + o, e.2 + o) ∈ fragmentAt o := by
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hmcat : (e.1 + o, e.2 + o) ∈ (fragmentAt 0) ++ (fragmentAt 9) ++ (fragmentAt 18) := by
    rcases ho with rfl | rfl | rfl
    · have hm0 : e ∈ fragmentAt 0 := by simpa using hm
      simp [hm0]
    · simp [hm]
    · simp [hm]
  exact of_decide_eq_true (List.all_eq_true.mp hall _ hmcat)

/-- Fragment vertices lie in `0,…,8`. -/
theorem fragment_bounds {e : ℕ × ℕ} (he : e ∈ fragment) : e.1 < 9 ∧ e.2 < 9 := by
  have h : fragment.all (fun e => decide (e.1 < 9 ∧ e.2 < 9)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

/-- Fragment edges are oriented increasingly. -/
theorem fragment_lt {e : ℕ × ℕ} (he : e ∈ fragment) : e.1 < e.2 := by
  have h : fragment.all (fun e => decide (e.1 < e.2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

/-- Constructor for a vertex in block `b` with local label `l`. -/
def mkVert (k b l : ℕ) (hb : b < k) (hl : l < 28) : Fin (28 * k) :=
  ⟨28 * b + l, by omega⟩

/-- An internal block edge is an edge of `chainGraph k`. The two side conditions
say that the left and right port edges have not been removed at this block. -/
theorem internal_adj (k : ℕ) {b u v : ℕ} (hb : b < k) (hu : u < 28) (hv : v < 28)
    (he : (u, v) ∈ hEdges)
    (hleft : (u, v) = (1, 2) → b = 0)
    (hright : (u, v) = (19, 20) → ¬ b + 1 < k) :
    (chainGraph k).Adj
      (mkVert k b u hb hu)
      (mkVert k b v hb hv) := by
  rw [chainGraph_adj]
  have hlt : u < v := hEdge_lt he
  have hdivu : (28 * b + u) / 28 = b := by omega
  have hdivv : (28 * b + v) / 28 = b := by omega
  have hmodu : (28 * b + u) % 28 = u := by omega
  have hmodv : (28 * b + v) % 28 = v := by omega
  constructor
  · intro hxy
    have hvaleq := congrArg Fin.val hxy
    simp [mkVert] at hvaleq
    omega
  · unfold chainRel
    left
    left
    change (28 * b + u) / 28 = (28 * b + v) / 28 ∧
      ((28 * b + u) % 28, (28 * b + v) % 28) ∈ hEdges ∧
      ¬(((28 * b + u) % 28, (28 * b + v) % 28) = (1, 2) ∧
        0 < (28 * b + u) / 28) ∧
      ¬(((28 * b + u) % 28, (28 * b + v) % 28) = (19, 20) ∧
        (28 * b + u) / 28 + 1 < k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdivu, hdivv]
    · simpa [hmodu, hmodv] using he
    · intro hbad
      rcases hbad with ⟨hpair, hpos⟩
      have hb0 := hleft (by simpa [hmodu, hmodv] using hpair)
      omega
    · intro hbad
      rcases hbad with ⟨hpair, hltblk⟩
      have hltblk' : b + 1 < k := by simpa [hdivu] using hltblk
      exact hright (by simpa [hmodu, hmodv] using hpair) hltblk' 

/-- A forward `chainRel` step goes from a numerically smaller label to a larger one. -/
theorem chainRel_lt {k u v : ℕ} (h : chainRel k u v) : u < v := by
  rcases h with ⟨hblock, he, -, -⟩ | ⟨hnext, hport⟩
  · have hlt : (u % 28) < (v % 28) := hEdge_lt he
    omega
  · rcases hport with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega

theorem chainRel_not_reverse {k u v : ℕ} (h : chainRel k u v) : ¬ chainRel k v u := by
  intro hr
  have h₁ := chainRel_lt h
  have h₂ := chainRel_lt hr
  omega

/-- The index of one of the `k+2` pairwise disjoint obstructing fragments:
`inl j` is the centre fragment of block `j`, `inr 0` is the left fragment of block `0`,
and `inr 1` is the right fragment of the last block. -/
abbrev FragIndex (k : ℕ) := Fin k ⊕ Fin 2

def fragBlock (k : ℕ) : FragIndex k → ℕ
  | .inl j => j.val
  | .inr t => if t.val = 0 then 0 else k - 1

def fragOffset (k : ℕ) : FragIndex k → ℕ
  | .inl _ => 9
  | .inr t => if t.val = 0 then 0 else 18

theorem fragBlock_lt {k : ℕ} (hk : 1 ≤ k) (i : FragIndex k) : fragBlock k i < k := by
  cases i with
  | inl j => exact j.isLt
  | inr t =>
      by_cases ht : t.val = 0 <;> simp [fragBlock, ht] <;> omega

theorem fragOffset_add_lt (k : ℕ) (i : FragIndex k) {a : ℕ} (ha : a < 9) :
    fragOffset k i + a < 28 := by
  cases i with
  | inl j => simp [fragOffset]; omega
  | inr t =>
      by_cases ht : t.val = 0 <;> simp [fragOffset, ht] <;> omega

/-- Vertex `a` (a vertex index inside the abstract nine-vertex fragment) in the fragment
selected by `i`. -/
def fragVertex (k : ℕ) (hk : 1 ≤ k) (i : FragIndex k) (a : ℕ)
    (ha : a < 9) : Fin (28 * k) :=
  mkVert k (fragBlock k i) (fragOffset k i + a)
    (fragBlock_lt hk i) (fragOffset_add_lt k i ha)

theorem fragVertex_congruent {k : ℕ} {hk : 1 ≤ k} {i : FragIndex k} {a b : ℕ}
    (ha : a < 9) (hb : b < 9)
    (h : fragVertex k hk i a ha = fragVertex k hk i b hb) : a = b := by
  have hv := congrArg Fin.val h
  simp [fragVertex, mkVert] at hv
  omega

/-- Vertex ranges of distinct selected fragments are disjoint. Hence a shared concrete
vertex forces the two fragment indices to be equal. -/
theorem fragVertex_placement_injective {k : ℕ} {hk : 1 ≤ k}
    {i j : FragIndex k} {a b : ℕ} (ha : a < 9) (hb : b < 9)
    (h : fragVertex k hk i a ha = fragVertex k hk j b hb) : i = j := by
  have hv := congrArg Fin.val h
  simp [fragVertex, mkVert] at hv
  have hoi : fragOffset k i + a < 28 := fragOffset_add_lt k i ha
  have hoj : fragOffset k j + b < 28 := fragOffset_add_lt k j hb
  have hparts : fragBlock k i = fragBlock k j ∧
      fragOffset k i + a = fragOffset k j + b := by
    omega
  cases i with
  | inl ii =>
      cases j with
      | inl jj =>
          simp [fragBlock, fragOffset] at hparts
          have hij : ii.val = jj.val := by omega
          exact congrArg Sum.inl (Fin.ext hij)
      | inr tt =>
          fin_cases tt <;> simp [fragBlock, fragOffset] at hparts <;> omega
  | inr ss =>
      cases j with
      | inl jj =>
          fin_cases ss <;> simp [fragBlock, fragOffset] at hparts <;> omega
      | inr tt =>
          fin_cases ss <;> fin_cases tt <;>
            simp [fragBlock, fragOffset] at hparts ⊢ <;> omega

/-- The image of an abstract fragment edge in the selected concrete fragment. -/
def fragEdge (k : ℕ) (hk : 1 ≤ k) (i : FragIndex k)
    (e : ℕ × ℕ) (he : e ∈ fragment) : Sym2 (Fin (28 * k)) :=
  s(fragVertex k hk i e.1 (fragment_bounds he).1,
    fragVertex k hk i e.2 (fragment_bounds he).2)

/-- The shifted fragment edge is present in the chain. -/
theorem frag_edge_adj (k : ℕ) (hk : 1 ≤ k) (i : FragIndex k)
    {e : ℕ × ℕ} (he : e ∈ fragment) :
    (chainGraph k).Adj
      (fragVertex k hk i e.1 (fragment_bounds he).1)
      (fragVertex k hk i e.2 (fragment_bounds he).2) := by
  have h9₁ : e.1 < 9 := (fragment_bounds he).1
  have h9₂ : e.2 < 9 := (fragment_bounds he).2
  cases i with
  | inl j =>
      have ho : (9 : ℕ) = 0 ∨ 9 = 9 ∨ 9 = 18 := Or.inr (Or.inl rfl)
      have heh : (e.1 + 9, e.2 + 9) ∈ hEdges := shifted_fragment_mem_hEdges ho he
      have hb : j.val < k := j.isLt
      have hu : e.1 + 9 < 28 := by omega
      have hv : e.2 + 9 < 28 := by omega
      simpa [fragVertex, fragBlock, fragOffset, Nat.add_comm] using
        internal_adj k hb hu hv heh
          (by
            intro hp
            have hp1 := congrArg Prod.fst hp
            simp at hp1)
          (by
            intro hp
            have hp1 := congrArg Prod.fst hp
            simp at hp1
            omega)
  | inr t =>
      fin_cases t
      · have ho : (0 : ℕ) = 0 ∨ 0 = 9 ∨ 0 = 18 := Or.inl rfl
        have heh0 : (e.1 + 0, e.2 + 0) ∈ hEdges := shifted_fragment_mem_hEdges ho he
        have heh : (e.1, e.2) ∈ hEdges := by simpa using heh0
        have hb : 0 < k := by omega
        have hu : e.1 < 28 := by omega
        have hv : e.2 < 28 := by omega
        simpa [fragVertex, fragBlock, fragOffset, Nat.add_comm] using
          internal_adj k hb hu hv heh
            (by intro hp; rfl)
            (by
              intro hp
              have hp1 := congrArg Prod.fst hp
              simp at hp1
              omega)
      · have ho : (18 : ℕ) = 0 ∨ 18 = 9 ∨ 18 = 18 := Or.inr (Or.inr rfl)
        have heh : (e.1 + 18, e.2 + 18) ∈ hEdges := shifted_fragment_mem_hEdges ho he
        have hb : k - 1 < k := Nat.sub_lt (by omega : 0 < k) (by decide : 0 < 1)
        have hu : e.1 + 18 < 28 := by omega
        have hv : e.2 + 18 < 28 := by omega
        simpa [fragVertex, fragBlock, fragOffset, Nat.add_comm] using
          internal_adj k hb hu hv heh
            (by
              intro hp
              have hp1 := congrArg Prod.fst hp
              simp at hp1)
            (by
              intro hp hlt
              have hp1 := congrArg Prod.fst hp
              have hp2 := congrArg Prod.snd hp
              simp at hp1 hp2
              have hk1 : k - 1 + 1 = k := by omega
              omega)

/-- Embed a nonzero colouring colour in `Fin 4`; zero is reserved for deleted edges. -/
def colorUp (x : Fin 3) : Fin 4 := ⟨x.val + 1, by omega⟩

theorem colorUp_ne_zero (x : Fin 3) : colorUp x ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [colorUp] at hv

theorem colorUp_injective : Function.Injective colorUp := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [colorUp] at hv
  omega

/-- In a proper edge colouring, two distinct incident edges have different colours.
The orientations of the two pairs are irrelevant. -/
theorem edgeColor_ne_of_touch {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (col : Sym2 V → Fin 3)
    (hc : ∀ u v w, H.Adj u v → H.Adj u w → v ≠ w → col s(u, v) ≠ col s(u, w))
    {a b x y : V} (hab : H.Adj a b) (hxy : H.Adj x y)
    (htouch : a = x ∨ a = y ∨ b = x ∨ b = y)
    (hne : s(a, b) ≠ s(x, y)) :
    col s(a, b) ≠ col s(x, y) := by
  rcases htouch with hax | hay | hbx | hby
  · subst x
    have hby' : b ≠ y := by
      intro hbz
      apply hne
      simp [hbz]
    exact hc a b y hab (by simpa using hxy) hby'
  · subst y
    have hbx' : b ≠ x := by
      intro hbz
      apply hne
      rw [hbz]
      exact Sym2.eq_swap
    have hcol := hc a b x hab hxy.symm hbx'
    exact fun heq =>
      hcol (heq.trans (congrArg col (Sym2.eq_swap (a := x) (b := a))))
  · subst x
    have hay' : a ≠ y := by
      intro haz
      apply hne
      rw [haz]
      exact Sym2.eq_swap
    have hcol := hc b a y hab.symm (by simpa using hxy) hay'
    exact fun heq =>
      hcol ((congrArg col (Sym2.eq_swap (a := a) (b := b))).symm.trans heq)
  · subst y
    have hax' : a ≠ x := by
      intro haz
      apply hne
      simp [haz]
    have hcol := hc b a x hab.symm hxy.symm hax'
    exact fun heq =>
      hcol (((congrArg col (Sym2.eq_swap (a := a) (b := b))).symm.trans heq).trans
        (congrArg col (Sym2.eq_swap (a := x) (b := b))))

/-- The concrete images of two distinct abstract fragment edges are distinct. -/
theorem frag_mapped_edge_ne {k : ℕ} {hk : 1 ≤ k} (i : FragIndex k)
    {e f : ℕ × ℕ} (he : e ∈ fragment) (hf : f ∈ fragment) (hef : e ≠ f) :
    fragEdge k hk i e he ≠ fragEdge k hk i f hf := by
  intro hEq
  have hcases := Sym2.eq_iff.mp hEq
  have helt := fragment_lt he
  have hflt := fragment_lt hf
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h11 : e.1 = f.1 :=
      fragVertex_congruent (fragment_bounds he).1 (fragment_bounds hf).1 h1
    have h22 : e.2 = f.2 :=
      fragVertex_congruent (fragment_bounds he).2 (fragment_bounds hf).2 h2
    apply hef
    exact Prod.ext h11 h22
  · have h12 : e.1 = f.2 :=
      fragVertex_congruent (fragment_bounds he).1 (fragment_bounds hf).2 h1
    have h21 : e.2 = f.1 :=
      fragVertex_congruent (fragment_bounds he).2 (fragment_bounds hf).1 h2
    omega

/-- If no edge of a selected fragment is deleted, a colouring of the deleted chain
restricts to a proper nonzero colouring of that abstract fragment -- impossible. -/
theorem fragment_uncolorable (k : ℕ) (hk : 1 ≤ k) (i : FragIndex k)
    (D : Set (Sym2 (Fin (28 * k)))) (col : Sym2 (Fin (28 * k)) → Fin 3)
    (hc : ∀ u v w, ((chainGraph k).deleteEdges D).Adj u v →
      ((chainGraph k).deleteEdges D).Adj u w → v ≠ w → col s(u, v) ≠ col s(u, w))
    (hnone : ∀ e (he : e ∈ fragment), fragEdge k hk i e he ∉ D) :
    False := by
  let legacyCol : Coloring := fun e =>
    if he : e ∈ fragment then colorUp (col (fragEdge k hk i e he)) else 0
  have hadj (e : ℕ × ℕ) (he : e ∈ fragment) :
      ((chainGraph k).deleteEdges D).Adj
        (fragVertex k hk i e.1 (fragment_bounds he).1)
        (fragVertex k hk i e.2 (fragment_bounds he).2) := by
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨frag_edge_adj k hk i he, hnone e he⟩
  have hp : proper fragment legacyCol = true := by
    apply List.all_eq_true.mpr
    intro e he
    apply List.all_eq_true.mpr
    intro f hf
    cases htouch : touches e f
    · simp [goodPair, htouch]
    · rw [goodPair, htouch]
      simp only [Bool.not_true, Bool.false_or]
      apply decide_eq_true
      by_cases hef : e = f
      · exact Or.inl hef
      · refine Or.inr (Or.inr (Or.inr ?_))
        have htouchprop : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 := by
          exact of_decide_eq_true (by simpa [touches] using htouch)
        have ctouch :
            fragVertex k hk i e.1 (fragment_bounds he).1 =
              fragVertex k hk i f.1 (fragment_bounds hf).1 ∨
            fragVertex k hk i e.1 (fragment_bounds he).1 =
              fragVertex k hk i f.2 (fragment_bounds hf).2 ∨
            fragVertex k hk i e.2 (fragment_bounds he).2 =
              fragVertex k hk i f.1 (fragment_bounds hf).1 ∨
            fragVertex k hk i e.2 (fragment_bounds he).2 =
              fragVertex k hk i f.2 (fragment_bounds hf).2 := by
          rcases htouchprop with h | h | h | h <;> simp [h]
        have hmain := edgeColor_ne_of_touch col hc (hadj e he) (hadj f hf) ctouch
          (frag_mapped_edge_ne i he hf hef)
        intro hup
        have hup' :
            colorUp (col (fragEdge k hk i e he)) =
              colorUp (col (fragEdge k hk i f hf)) := by
          simpa [legacyCol, he, hf] using hup
        exact hmain (colorUp_injective hup')
  have hnz : ∀ e ∈ fragment, legacyCol e ≠ 0 := by
    intro e he
    simp [legacyCol, he, colorUp_ne_zero]
  have hcomplete := colorableFrom_complete fragment fragment [] legacyCol hp hnz
    (fun _ h => h) (by simp)
  rw [fragment_not_colorable] at hcomplete
  contradiction

/-- Every selected fragment contains at least one deleted edge. -/
theorem fragment_hit (k : ℕ) (hk : 1 ≤ k) (i : FragIndex k)
    (D : Set (Sym2 (Fin (28 * k)))) (col : Sym2 (Fin (28 * k)) → Fin 3)
    (hc : ∀ u v w, ((chainGraph k).deleteEdges D).Adj u v →
      ((chainGraph k).deleteEdges D).Adj u w → v ≠ w → col s(u, v) ≠ col s(u, w)) :
    ∃ e : ℕ × ℕ, ∃ he : e ∈ fragment, fragEdge k hk i e he ∈ D := by
  by_contra hno
  have hnone : ∀ e (he : e ∈ fragment), fragEdge k hk i e he ∉ D := by
    intro e he hd
    exact hno ⟨e, he, hd⟩
  exact fragment_uncolorable k hk i D col hc hnone

/-- The set of concrete edges belonging to the selected fragment. -/
def fragmentImage (k : ℕ) (hk : 1 ≤ k) (i : FragIndex k) : Set (Sym2 (Fin (28 * k))) :=
  {z | ∃ e, ∃ he : e ∈ fragment, z = fragEdge k hk i e he}

theorem fragmentImage_index_eq {k : ℕ} {hk : 1 ≤ k} {i j : FragIndex k}
    {z : Sym2 (Fin (28 * k))}
    (hzi : z ∈ fragmentImage k hk i) (hzj : z ∈ fragmentImage k hk j) : i = j := by
  rcases hzi with ⟨e, he, rfl⟩
  rcases hzj with ⟨f, hf, hz⟩
  have hEq : fragEdge k hk i e he = fragEdge k hk j f hf := hz
  have hcases := Sym2.eq_iff.mp hEq
  rcases hcases with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact fragVertex_placement_injective (fragment_bounds he).1 (fragment_bounds hf).1 h1
  · exact fragVertex_placement_injective (fragment_bounds he).1 (fragment_bounds hf).2 h1

theorem chain_resistance_lower (k : ℕ) (hk : 1 ≤ k) :
    ∀ D : Set (Sym2 (Fin (28 * k))), D ⊆ (chainGraph k).edgeSet →
      EdgeColourable3 ((chainGraph k).deleteEdges D) → k + 2 ≤ D.ncard := by
  classical
  intro D hsub hcol
  rcases hcol with ⟨col, hc⟩
  have key : ∀ i : FragIndex k,
      ∃ z : Sym2 (Fin (28 * k)), z ∈ D ∧ z ∈ fragmentImage k hk i := by
    intro i
    rcases fragment_hit k hk i D col hc with ⟨e, he, hd⟩
    exact ⟨fragEdge k hk i e he, hd, ⟨e, he, rfl⟩⟩
  choose f hfD hfim using key
  have hinj_sum : Function.Injective f := by
    intro i j hij
    have hjmem : f i ∈ fragmentImage k hk j := by
      rw [hij]
      exact hfim j
    exact fragmentImage_index_eq (hfim i) hjmem
  let ffin : Fin (k + 2) → Sym2 (Fin (28 * k)) :=
    f ∘ (finSumFinEquiv.symm : Fin (k + 2) → FragIndex k)
  have hinj : Function.Injective ffin :=
    hinj_sum.comp (finSumFinEquiv.symm.injective)
  have hmem : ∀ i, ffin i ∈ D := fun i => hfD _
  have hEnc : (k + 2 : ℕ∞) ≤ D.encard :=
    (Set.le_encard_iff_exists_fin_injective D (k + 2)).mpr ⟨ffin, hmem, hinj⟩
  have hfin : D.Finite := Set.toFinite _
  rw [← Nat.cast_le (α := ℕ∞), hfin.cast_ncard_eq]
  exact hEnc

end ResistanceProof
end AllieSpec
