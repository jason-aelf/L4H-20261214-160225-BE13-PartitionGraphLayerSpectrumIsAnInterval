-- trureturing-ref: 75127683e168dc9c083bd396b4ac4042b34a7ba2
import Target
import PartitionLayers.Lower

open D5.S3.Combinatorics.Partitions.LyudogovskiySimplex

private theorem triangular_monotone : Monotone triangular := by
  intro a b hab
  unfold triangular
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul hab (Nat.add_le_add_right hab 1)

private theorem spectrum_interval (n : ℕ) (hn : 0 < n) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ∈ Set.range (localDimension (n := n)))
    (hc : c ∈ Set.range (localDimension (n := n))) :
    b ∈ Set.range (localDimension (n := n)) := by
  by_cases hb : b = 0
  · have h : a = b := by omega
    rwa [← h]
  obtain ⟨p, hp⟩ := hc
  have hlayer : (layer c n).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hsize : triangular c + 1 ≤ n := (threshold_result.1 c).2.2 ⟨hn, hlayer⟩
  exact PartitionLayers.exists_exact_layer n b (by omega)
    ((Nat.add_le_add_right (triangular_monotone hbc) 1).trans hsize)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro n hn smallPart adjacent frozenCliques frozenDimension spectrum a b c hab hbc ha hc
  have hcliques : frozenCliques = cliques n := by
    dsimp only [frozenCliques, adjacent, smallPart]
    unfold cliques
    apply Finset.filter_congr
    intro C _
    rfl
  have hspectrum : spectrum = Set.range (localDimension (n := n)) := by
    dsimp only [spectrum, frozenDimension, localDimension]
    rw [hcliques]
    rfl
  rw [hspectrum] at ha hc ⊢
  exact spectrum_interval n hn a b c hab hbc ha hc
