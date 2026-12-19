import Target

private def A_4F22 : Matrix (Fin 5) (Fin 5) (ZMod 2)
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 1
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 0
  | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 1
  | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => 0 | 4, 4 => 1

private lemma A_4F22_ne_zero : A_4F22 ≠ 0 := by
  intro h
  have h00 : A_4F22 0 0 = 0 := congr_fun (congr_fun h 0) 0
  exact absurd h00 (by decide)

private lemma A_4F22_nullspace :
    ∀ (i : Fin 5) (j : Fin 5),
      (Finset.sum Finset.univ (fun r : Fin 5 =>
        Finset.sum Finset.univ (fun c : Fin 5 =>
          if (i = r ∧ j.val ≤ c.val + 1 ∧ c.val ≤ j.val + 1) ∨
             (j = c ∧ i.val ≤ r.val + 1 ∧ r.val ≤ i.val + 1)
          then A_4F22 r c else 0))) = 0 := by
  decide

private lemma no_ns_1 :
    ¬ ∃ A : Matrix (Fin 0) (Fin 0) (ZMod 2),
      A ≠ 0 ∧
      ∀ (i : Fin 0) (j : Fin 0),
        (Finset.sum Finset.univ (fun r : Fin 0 =>
          Finset.sum Finset.univ (fun c : Fin 0 =>
            if (i = r ∧ j.val ≤ c.val + 1 ∧ c.val ≤ j.val + 1) ∨
               (j = c ∧ i.val ≤ r.val + 1 ∧ r.val ≤ i.val + 1)
            then A r c else 0))) = 0 := by
  rintro ⟨A, hne, _⟩
  apply hne
  ext i
  exact Fin.elim0 i

private lemma no_ns_2 :
    ¬ ∃ A : Matrix (Fin 1) (Fin 1) (ZMod 2),
      A ≠ 0 ∧
      ∀ (i : Fin 1) (j : Fin 1),
        (Finset.sum Finset.univ (fun r : Fin 1 =>
          Finset.sum Finset.univ (fun c : Fin 1 =>
            if (i = r ∧ j.val ≤ c.val + 1 ∧ c.val ≤ j.val + 1) ∨
               (j = c ∧ i.val ≤ r.val + 1 ∧ r.val ≤ i.val + 1)
            then A r c else 0))) = 0 := by
  rintro ⟨A, hne, hA⟩
  apply hne
  ext i j
  fin_cases i; fin_cases j
  have h00 := hA 0 0
  simpa using h00

private lemma no_ns_3 :
    ¬ ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      A ≠ 0 ∧
      ∀ (i : Fin 2) (j : Fin 2),
        (Finset.sum Finset.univ (fun r : Fin 2 =>
          Finset.sum Finset.univ (fun c : Fin 2 =>
            if (i = r ∧ j.val ≤ c.val + 1 ∧ c.val ≤ j.val + 1) ∨
               (j = c ∧ i.val ≤ r.val + 1 ∧ r.val ≤ i.val + 1)
            then A r c else 0))) = 0 := by
  rintro ⟨A, hne, hA⟩
  have h00 := hA 0 0
  have h01 := hA 0 1
  have h10 := hA 1 0
  have h11 := hA 1 1
  simp [Fin.sum_univ_two] at h00 h01 h10 h11
  have hall : A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 := by
    generalize A 0 0 = a at h00 h01 h10 h11 ⊢
    generalize A 0 1 = b at h00 h01 h10 h11 ⊢
    generalize A 1 0 = c at h00 h01 h10 h11 ⊢
    generalize A 1 1 = d at h00 h01 h10 h11 ⊢
    revert a b c d
    decide
  apply hne
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hall]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hprime :
      (∃ A : Matrix (Fin (6 - 1)) (Fin (6 - 1)) (ZMod 2),
        A ≠ 0 ∧
        ∀ (i : Fin (6 - 1)) (j : Fin (6 - 1)),
          (Finset.sum Finset.univ (fun r : Fin (6 - 1) =>
            Finset.sum Finset.univ (fun c : Fin (6 - 1) =>
              if (i = r ∧ j.val ≤ c.val + 1 ∧ c.val ≤ j.val + 1) ∨
                 (j = c ∧ i.val ≤ r.val + 1 ∧ r.val ≤ i.val + 1)
              then A r c else 0))) = 0) ∧
      ∀ d : ℕ, 0 < d → d < 6 → d ∣ 6 →
        ¬ ∃ A : Matrix (Fin (d - 1)) (Fin (d - 1)) (ZMod 2),
          A ≠ 0 ∧
          ∀ (i : Fin (d - 1)) (j : Fin (d - 1)),
            (Finset.sum Finset.univ (fun r : Fin (d - 1) =>
              Finset.sum Finset.univ (fun c : Fin (d - 1) =>
                if (i = r ∧ j.val ≤ c.val + 1 ∧ c.val ≤ j.val + 1) ∨
                   (j = c ∧ i.val ≤ r.val + 1 ∧ r.val ≤ i.val + 1)
                then A r c else 0))) = 0 := by
    refine ⟨⟨A_4F22, A_4F22_ne_zero, A_4F22_nullspace⟩, ?_⟩
    intro d hdpos hdlt hdvd
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by
      interval_cases d <;> omega
    rcases hd with rfl | rfl | rfl
    · exact no_ns_1
    · exact no_ns_2
    · exact no_ns_3
  have hiff := h 6 (by omega) hprime
  have hnot_super :
      ¬ ((∃ A : Matrix (Fin (6 - 1)) (Fin (6 - 1)) (ZMod 2),
            A ≠ 0 ∧
            ∀ (i : Fin (6 - 1)) (j : Fin (6 - 1)),
              (Finset.sum Finset.univ (fun r : Fin (6 - 1) =>
                Finset.sum Finset.univ (fun c : Fin (6 - 1) =>
                  if (i = r ∧ j.val ≤ c.val + 1 ∧ c.val ≤ j.val + 1) ∨
                     (j = c ∧ i.val ≤ r.val + 1 ∧ r.val ≤ i.val + 1)
                  then A r c else 0))) = 0) ∧
          ¬ ∃ A : Matrix (Fin (6 - 1)) (Fin (6 - 1)) (ZMod 2),
            (A ≠ 0 ∧
              ∀ (i : Fin (6 - 1)) (j : Fin (6 - 1)),
                (Finset.sum Finset.univ (fun r : Fin (6 - 1) =>
                  Finset.sum Finset.univ (fun c : Fin (6 - 1) =>
                    if (i = r ∧ j.val ≤ c.val + 1 ∧ c.val ≤ j.val + 1) ∨
                       (j = c ∧ i.val ≤ r.val + 1 ∧ r.val ≤ i.val + 1)
                    then A r c else 0))) = 0) ∧
              ((∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0))) := by
    rintro ⟨_, hno⟩
    apply hno
    refine ⟨A_4F22, ⟨A_4F22_ne_zero, A_4F22_nullspace⟩, Or.inl ⟨2, fun j => by fin_cases j <;> rfl⟩⟩
  rcases hiff.mp hnot_super with ⟨k, hk, h6⟩
  have h2k : 2 ^ (2 * k) = 7 := by omega
  have hpow : 4 ≤ 2 ^ (2 * k) := by
    have : 2 * 1 ≤ 2 * k := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) this
  have heven : 2 ∣ 2 ^ (2 * k) := by
    have : 1 ≤ 2 * k := by omega
    exact dvd_pow_self 2 (by omega)
  omega
