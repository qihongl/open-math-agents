import OMAStatements.S_oeis_a392664

open OMA.S_oeis_a392664 in
theorem OMA.solution : type_of% @OMA.S_oeis_a392664.main := by
  -- In row n the coefficients sum to 5 - 3n. This bounds each odd-row
  -- interior entry from above. In the next even row at least one parent of
  -- each interior entry satisfies that bound, even beside the boundary.
  have row (n k : ℕ) (left : 1 ≤ k) (right : k ≤ n) :
      if Even n then 1 ≤ T n k else
        T n k ≤ if k = 1 ∨ k = n then 1 else 5 - 3 * (n : ℤ) := by
    induction n generalizing k with
    | zero => omega
    | succ n ih =>
      by_cases edge : k = 1 ∨ k = n + 1
      · simp [T, edge]
      have inner : 1 < k ∧ k < n + 1 := by omega
      rw [T, if_neg edge, if_pos inner, if_neg edge]
      simp only [Nat.even_add_one]
      let a : ℤ := -3 * ((n : ℤ) + 1) + 3 * (k : ℤ) + 1
      let b : ℤ := -3 * (k : ℤ) + 3 + 1
      have ha : a ≤ -2 := by dsimp [a]; omega
      have hb : b ≤ -2 := by dsimp [b]; omega
      have sum : a + b = 5 - 3 * ((n : ℤ) + 1) := by dsimp [a, b]; ring
      have x := ih (k - 1) (by omega) (by omega)
      have y := ih k (by omega) (by omega)
      by_cases even : Even n
      · simp only [even, if_true, not_true_eq_false, if_false] at x y ⊢
        change a * T n (k - 1) + b * T n k ≤ 5 - 3 * ((n : ℤ) + 1)
        linarith only [sum, mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) (sub_nonneg.mpr x),
          mul_nonpos_of_nonpos_of_nonneg (show b ≤ 0 by omega) (sub_nonneg.mpr y)]
      · simp only [even, if_false, not_false_eq_true, if_true] at x y ⊢
        change 1 ≤ a * T n (k - 1) + b * T n k
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp even
        have hn : (3 : ℤ) ≤ n := by omega
        have bounds : T n (k - 1) ≤ 1 ∧ T n k ≤ 1 ∧
            (T n (k - 1) ≤ 5 - 3 * (n : ℤ) ∨ T n k ≤ 5 - 3 * (n : ℤ)) := by
          split at x <;> split at y <;> omega
        obtain ⟨hx, hy, small⟩ := bounds
        have leftProduct := mul_nonneg (show 0 ≤ -a - 2 by omega) (sub_nonneg.mpr hx)
        have rightProduct := mul_nonneg (show 0 ≤ -b - 2 by omega) (sub_nonneg.mpr hy)
        rcases small with h | h <;> linarith
  intro n k even left right
  have h := row n k left right
  rw [if_pos even] at h
  omega
