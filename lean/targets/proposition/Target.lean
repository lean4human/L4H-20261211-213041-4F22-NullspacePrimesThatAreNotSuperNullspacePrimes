import Mathlib

def wishpool_target_prop : Prop :=
  let isNullspaceMatrix :=
    fun (m n : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)) =>
      A ≠ 0 ∧
        ∀ (i : Fin m) (j : Fin n),
          (Finset.sum Finset.univ (fun r : Fin m =>
            Finset.sum Finset.univ (fun c : Fin n =>
              if (i = r ∧ j.val ≤ c.val + 1 ∧ c.val ≤ j.val + 1) ∨
                 (j = c ∧ i.val ≤ r.val + 1 ∧ r.val ≤ i.val + 1)
              then A r c else 0))) = 0
  let hasSquareNullspaceMatrix := fun (n : ℕ) =>
    ∃ A : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2),
      isNullspaceMatrix (n - 1) (n - 1) A
  let isNullspacePrime := fun (n : ℕ) =>
    hasSquareNullspaceMatrix n ∧
      ∀ d : ℕ, 0 < d → d < n → d ∣ n → ¬ hasSquareNullspaceMatrix d
  let isSuperNullspacePrime := fun (n : ℕ) =>
    hasSquareNullspaceMatrix n ∧
      ¬ ∃ A : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2),
        isNullspaceMatrix (n - 1) (n - 1) A ∧
          ((∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0))
  ∀ n : ℕ, 0 < n → isNullspacePrime n →
    (¬ isSuperNullspacePrime n ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (2 * k) - 1)
