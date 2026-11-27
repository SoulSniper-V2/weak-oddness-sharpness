import SnarkOddness.BlockData

/-
Kernel-checked transcription guard for the external artifact.

`BlockData.hEdges` is the authoritative graph inside the Lean development.  The
definitions below decode the graph6 string stored in
`artifacts/family/family_block_certificates.json` and prove that its decoded
edge set is exactly the hard-coded Lean edge set (same members, no duplicate
edges, same length).  This removes the manual transcription step from the
trusted correspondence, while leaving the edge-order choice in `BlockData`
unchanged.
-/

namespace SnarkOddness

/-- The graph6 string for the 28-vertex block, copied verbatim from the artifact. -/
def hArtifactGraph6 : String := "[hAAPWU???_@?@_??A??Q?@W?AoO????C??@???G?_????O???Q???J???Ao_C?_"

/-- One graph6 adjacency bit.  Bits are packed six per character, most
significant bit first, after the initial vertex-count character. -/
def graph6Bit (chars : List Char) (k : Nat) : Bool :=
  let c := chars.getD (1 + k / 6) (Char.ofNat 63)
  let x := c.toNat - 63
  x.testBit (5 - k % 6)

/-- Decode a graph6 string with fewer than 63 vertices.  Edges are emitted in
the graph6 upper-triangular scan order `(i,j)` with `i < j`. -/
def graph6Edges (s : String) : List Edge :=
  let chars := s.toList
  let n := (chars.getD 0 (Char.ofNat 63)).toNat - 63
  (List.range n).flatMap fun j =>
    (List.range j).filterMap fun i =>
      let k := j * (j - 1) / 2 + i
      if graph6Bit chars k then some (i, j) else none

/-- Boolean list-inclusion test in both directions. -/
def sameEdgeSet (xs ys : List Edge) : Bool :=
  xs.all (fun e => ys.contains e) && ys.all (fun e => xs.contains e)

theorem sameEdgeSet_mem_iff (xs ys : List Edge)
    (h : sameEdgeSet xs ys = true) (e : Edge) :
    e ∈ xs ↔ e ∈ ys := by
  unfold sameEdgeSet at h
  obtain ⟨hxy, hyx⟩ := (Bool.and_eq_true _ _).mp h
  constructor
  · intro hx
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hxy e hx)
  · intro hy
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hyx e hy)

theorem hEdges_match_artifact_bool :
    sameEdgeSet hEdges (graph6Edges hArtifactGraph6) = true := by
  decide +kernel

theorem hEdges_artifact_length :
    (graph6Edges hArtifactGraph6).length = hEdges.length := by
  decide +kernel

theorem hEdges_artifact_nodup :
    hEdges.Nodup ∧ (graph6Edges hArtifactGraph6).Nodup := by
  decide +kernel

/-- Exact finite-set correspondence between the artifact graph and the graph
used in the Lean certificates. -/
theorem hEdges_artifact_transcription (e : Edge) :
    e ∈ hEdges ↔ e ∈ graph6Edges hArtifactGraph6 :=
  sameEdgeSet_mem_iff hEdges (graph6Edges hArtifactGraph6) hEdges_match_artifact_bool e

end SnarkOddness
