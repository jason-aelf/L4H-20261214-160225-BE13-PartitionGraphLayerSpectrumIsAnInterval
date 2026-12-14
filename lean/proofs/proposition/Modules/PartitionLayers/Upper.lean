import D5.S3.Combinatorics.Partitions.LyudogovskiySimplex

open D5.S3.Combinatorics.Partitions.LyudogovskiySimplex

namespace PartitionLayers

private theorem added_cell {A B : YoungDiagram} (h : A ≤ B) (hsize : B.card = A.card + 1) :
    ∃ c : ℕ × ℕ, B.cells \ A.cells = {c} := by
  apply Finset.card_eq_one.mp
  rw [Finset.card_sdiff_of_subset h]
  change B.card - A.card = 1
  omega

private theorem cell_from_difference {A B : YoungDiagram} {c : ℕ × ℕ}
    (h : B.cells \ A.cells = {c}) : c ∈ B ∧ c ∉ A := by
  have hm : c ∈ B.cells \ A.cells := by rw [h]; simp
  exact Finset.mem_sdiff.mp hm

private theorem equal_difference_cells {A B : YoungDiagram} {c x : ℕ × ℕ}
    (h : B.cells \ A.cells = {c}) (hx : x ∈ B) (hn : x ∉ A) : x = c := by
  have hh : x ∈ B.cells \ A.cells := Finset.mem_sdiff.mpr ⟨hx, hn⟩
  rw [h] at hh
  exact Finset.mem_singleton.mp hh

private theorem col_height_monotone {A B : YoungDiagram} (h : A ≤ B) :
    A.colLen 0 ≤ B.colLen 0 := by
  by_contra! hh
  have hm : (B.colLen 0, 0) ∈ A := YoungDiagram.mem_iff_lt_colLen.mpr hh
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (h hm))

private theorem one_cell_height {A B : YoungDiagram} (h : A ≤ B)
    (hsize : B.card = A.card + 1) : B.colLen 0 ≤ A.colLen 0 + 1 := by
  obtain ⟨c, hc⟩ := added_cell h hsize
  by_contra! hh
  have first : (A.colLen 0, 0) ∈ B := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have next : (A.colLen 0 + 1, 0) ∈ B := YoungDiagram.mem_iff_lt_colLen.mpr hh
  have eq₁ := equal_difference_cells hc first (fun ht => (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp ht))
  have eq₂ := equal_difference_cells hc next (fun ht => by
    have := YoungDiagram.mem_iff_lt_colLen.mp ht
    omega)
  have := congrArg Prod.fst (eq₁.trans eq₂.symm)
  omega

private theorem star_row_bound {n : ℕ} (hn : 0 < n) (C : Finset (Nat.Partition n))
    (X : YoungDiagram) (hsize : X.card = n - 1)
    (hsub : ∀ p ∈ C, X ≤ YoungDiagram.ofPartition p) :
    C.card ≤ X.colLen 0 + 1 := by
  classical
  have hm (p : C) := added_cell (hsub p.val p.property)
    (by rw [YoungDiagram.card_ofPartition, hsize]; omega)
  let cell (p : C) := Classical.choose (hm p)
  have hc (p : C) : (YoungDiagram.ofPartition p.val).cells \ X.cells = {cell p} :=
    Classical.choose_spec (hm p)
  have hheight (p : C) : (cell p).1 < X.colLen 0 + 1 := by
    have hu := one_cell_height (hsub p.val p.property)
      (by rw [YoungDiagram.card_ofPartition, hsize]; omega)
    have hmem := (cell_from_difference (hc p)).1
    have hle : ((cell p).1, 0) ≤ cell p := ⟨le_rfl, Nat.zero_le _⟩
    have hcol : ((cell p).1, 0) ∈ YoungDiagram.ofPartition p.val :=
      (YoungDiagram.ofPartition p.val).isLowerSet hle hmem
    exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hcol) hu
  let row (p : C) : Fin (X.colLen 0 + 1) := ⟨(cell p).1, hheight p⟩
  have hinj : Function.Injective row := by
    intro p q hrow
    have he : (cell p).1 = (cell q).1 := congrArg Fin.val hrow
    have equal : cell p = cell q := by
      rcases le_total (cell p).2 (cell q).2 with hl | hl
      · have hm' := (YoungDiagram.ofPartition q.val).isLowerSet
          ⟨he.le, hl⟩ (cell_from_difference (hc q)).1
        exact equal_difference_cells (hc q) hm' (cell_from_difference (hc p)).2
      · have hm' := (YoungDiagram.ofPartition p.val).isLowerSet
          ⟨he.ge, hl⟩ (cell_from_difference (hc p)).1
        exact (equal_difference_cells (hc p) hm' (cell_from_difference (hc q)).2).symm
    apply Subtype.ext
    apply diagram_injective
    apply YoungDiagram.ext
    rw [single_extension_cells (hsub p.val p.property) (hc p),
      single_extension_cells (hsub q.val q.property) (hc q), equal]
  simpa using Fintype.card_le_of_injective row hinj

private theorem top_row_bound {n : ℕ} (C : Finset (Nat.Partition n))
    (U : YoungDiagram) (hsize : U.card = n + 1)
    (hsub : ∀ p ∈ C, YoungDiagram.ofPartition p ≤ U) :
    C.card ≤ U.colLen 0 := by
  classical
  have hm (p : C) := added_cell (hsub p.val p.property)
    (by rw [YoungDiagram.card_ofPartition, hsize])
  let cell (p : C) := Classical.choose (hm p)
  have hc (p : C) : U.cells \ (YoungDiagram.ofPartition p.val).cells = {cell p} :=
    Classical.choose_spec (hm p)
  have hheight (p : C) : (cell p).1 < U.colLen 0 := by
    have hle : ((cell p).1, 0) ≤ cell p := ⟨le_rfl, Nat.zero_le _⟩
    have hm' : ((cell p).1, 0) ∈ U :=
      U.isLowerSet hle (cell_from_difference (hc p)).1
    exact YoungDiagram.mem_iff_lt_colLen.mp hm'
  have maximal (p : C) {x : ℕ × ℕ} (hx : x ∈ U) (hcx : cell p ≤ x) : x = cell p := by
    apply equal_difference_cells (hc p) hx
    intro hx'
    exact (cell_from_difference (hc p)).2 ((YoungDiagram.ofPartition p.val).isLowerSet hcx hx')
  let row (p : C) : Fin (U.colLen 0) := ⟨(cell p).1, hheight p⟩
  have hinj : Function.Injective row := by
    intro p q hrow
    have he : (cell p).1 = (cell q).1 := congrArg Fin.val hrow
    have equal : cell p = cell q := by
      rcases le_total (cell p).2 (cell q).2 with hl | hl
      · exact (maximal p (cell_from_difference (hc q)).1 ⟨he.le, hl⟩).symm
      · exact maximal q (cell_from_difference (hc p)).1 ⟨he.ge, hl⟩
    apply Subtype.ext
    apply diagram_injective
    apply YoungDiagram.ext
    rw [single_removal_cells (hsub p.val p.property) (hc p),
      single_removal_cells (hsub q.val q.property) (hc q), equal]
  simpa using Fintype.card_le_of_injective row hinj

theorem dimension_le_height {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    localDimension p ≤ (YoungDiagram.ofPartition p).colLen 0 := by
  classical
  unfold localDimension
  apply Finset.sup_le
  intro C hC
  obtain ⟨hc, hp⟩ := Finset.mem_filter.mp hC
  have clique : (graph n).IsClique (C : Set _) := (Finset.mem_filter.mp hc).2
  by_cases hcard : 2 ≤ C.card
  · rcases clique_star_or_top hn C clique hcard with ⟨X, hs, hsub⟩ | ⟨U, hs, hsub⟩
    · have h := star_row_bound hn C X hs hsub
      have hheight := col_height_monotone (hsub p hp)
      omega
    · have h := top_row_bound C U hs hsub
      have hheight := one_cell_height (hsub p hp) (by rw [YoungDiagram.card_ofPartition, hs])
      omega
  · omega

end PartitionLayers
