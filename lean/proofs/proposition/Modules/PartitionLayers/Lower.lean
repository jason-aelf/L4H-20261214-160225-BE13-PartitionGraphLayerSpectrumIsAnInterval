import PartitionLayers.Upper

open D5.S3.Combinatorics.Partitions.LyudogovskiySimplex

namespace PartitionLayers

private theorem mem_expanded (r e i j : ℕ) :
    (i, j) ∈ expandedStaircase r e ↔ i + j < r ∨ i = 0 ∧ j < r + e := by
  change (i, j) ∈ (staircase r).cells ∪ ({0} ×ˢ Finset.range (r + e)) ↔ _
  rw [Finset.mem_union]
  change (i, j) ∈ staircase r ∨ (i, j) ∈ ({0} ×ˢ Finset.range (r + e)) ↔ _
  simp [mem_staircase, and_comm, eq_comm]

private def corner (r e : ℕ) (i : Fin (r + 1)) : ℕ × ℕ :=
  (i, if i = 0 then r + e else r - i.val)

private theorem corner_outside (r e : ℕ) (i : Fin (r + 1)) :
    corner r e i ∉ expandedStaircase r e := by
  have hi := i.isLt
  by_cases hz : i = 0
  · subst i
    simp [corner, mem_expanded]
  · have hz' : i.val ≠ 0 := fun h => hz (Fin.ext h)
    simp only [corner, hz, ite_false, mem_expanded]
    omega

private theorem corner_predecessor (r e : ℕ) (i : Fin (r + 1)) (x : ℕ × ℕ)
    (h : x ≤ corner r e i) (hn : x ≠ corner r e i) : x ∈ expandedStaircase r e := by
  rcases x with ⟨row, col⟩
  have hi := i.isLt
  have hr := h.1
  have hc := h.2
  rw [mem_expanded]
  by_cases hz : i = 0
  · subst i
    simp only [corner, Fin.val_zero, ite_true] at hr hc hn
    right
    refine ⟨by omega, ?_⟩
    by_contra! hc'
    exact hn (Prod.ext (by omega) (by omega))
  · have hz' : i.val ≠ 0 := fun h => hz (Fin.ext h)
    simp only [corner, hz, ite_false] at hr hc hn
    left
    by_contra! hr'
    exact hn (Prod.ext (by omega) (by omega))

private def extension (r e : ℕ) (i : Fin (r + 1)) : YoungDiagram where
  cells := insert (corner r e i) (expandedStaircase r e).cells
  isLowerSet := by
    intro y x hxy hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · by_cases hc : x = corner r e i
      · exact Finset.mem_insert.mpr (Or.inl hc)
      · exact Finset.mem_insert.mpr (Or.inr (corner_predecessor r e i x hxy hc))
    · exact Finset.mem_insert.mpr (Or.inr ((expandedStaircase r e).isLowerSet hxy hy))

private theorem extension_size (r e : ℕ) (i : Fin (r + 1)) :
    (extension r e i).card = triangular r + e + 1 := by
  change (insert (corner r e i) (expandedStaircase r e).cells).card = _
  rw [Finset.card_insert_of_notMem (corner_outside r e i)]
  exact congrArg (· + 1) (expanded_card r e)

private def member (r e : ℕ) (i : Fin (r + 1)) : Nat.Partition (triangular r + e + 1) :=
  (extension r e i).toPartition (extension_size r e i)

private theorem member_injective (r e : ℕ) : Function.Injective (member r e) := by
  intro i j hij
  have h := congrArg YoungDiagram.ofPartition hij
  simp only [member, YoungDiagram.ofPartition_toPartition] at h
  have hm : corner r e i ∈ (extension r e j).cells := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hm with he | hm
  · exact Fin.ext (congrArg Prod.fst he)
  · exact (corner_outside r e i hm).elim

private theorem member_clique (r e : ℕ) :
    (graph (triangular r + e + 1)).IsClique
      ((Finset.univ.image (member r e) : Finset _) : Set _) := by
  intro p hp q hq hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
  have hcorner : corner r e i ≠ corner r e j := fun h =>
    hne (congrArg (member r e) (Fin.ext (congrArg Prod.fst h)))
  apply (transfer_iff_intersection (by omega) _ _).mpr
  simp only [member, YoungDiagram.ofPartition_toPartition]
  have hcells : ((extension r e i) ⊓ (extension r e j)).cells =
      (expandedStaircase r e).cells := by
    ext x
    simp only [YoungDiagram.cells_inf, extension, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hxi | hx, hxj | hx'⟩
      · exact (hcorner (hxi.symm.trans hxj)).elim
      · exact hx'
      · exact hx
      · exact hx
    · exact fun hx => ⟨Or.inr hx, Or.inr hx⟩
  change ((extension r e i) ⊓ (extension r e j)).cells.card = _
  rw [hcells]
  change (expandedStaircase r e).card = _
  rw [expanded_card]
  omega

private theorem first_member_height (r e : ℕ) (hr : 0 < r) :
    (YoungDiagram.ofPartition (member r e 0)).colLen 0 ≤ r := by
  by_contra! h
  have hm : (r, 0) ∈ YoungDiagram.ofPartition (member r e 0) :=
    YoungDiagram.mem_iff_lt_colLen.mpr h
  simp only [member, YoungDiagram.ofPartition_toPartition] at hm
  change (r, 0) ∈ insert (corner r e 0) (expandedStaircase r e).cells at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · have hz : r = 0 := congrArg Prod.fst he
    omega
  · have hh := (mem_expanded r e r 0).mp hm
    omega

theorem exists_exact_layer (n r : ℕ) (hr : 0 < r) (hn : triangular r + 1 ≤ n) :
    ∃ p : Nat.Partition n, localDimension p = r := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hn
  rw [he, Nat.add_right_comm]
  let C := Finset.univ.image (member r e)
  have hC : C.card = r + 1 := by
    rw [Finset.card_image_of_injective _ (member_injective r e)]
    simp
  have hp : member r e 0 ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have lo := clique_le_local C (member_clique r e) _ hp
  rw [hC] at lo
  have hi := dimension_le_height (by omega) (member r e 0)
  exact ⟨member r e 0, by have := first_member_height r e hr; omega⟩

end PartitionLayers
