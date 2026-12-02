import OMAReductions.R_oeis_a030127_R1

-- Reduction of the even-order step for the first nonintegral Somos term.

namespace OMA.R_oeis_a030127_R1_H1_R1

open Finset

/-- Half-orders relatively prime to 3. -/
def H1 : Prop := ∀ h : ℕ, 4 ≤ h → ¬ 3 ∣ h →
  let n := 2*h
  ∀ b : ℕ → ℤ, (∀ i < n, b i = 1) →
    (∀ i, n ≤ i → i < 2*n → b i = ∑ j ∈ Icc 1 h, b (i-j)*b (i-n+j)) →
    let first := ∑ j ∈ Icc 1 h, b (2*n-j)*b (n+j)
    let tail := ∑ j ∈ Icc 2 h, b (2*n+1-j)*b (n+1+j)
    ¬ ((h : ℤ) ∣ first ∧ (2*(h : ℤ)-1) ∣ tail-2*first)

/-- For odd half-orders divisible by 3, cancel the known common factor in
    the first division and express the second obstruction using the quotient. -/
def H2 : Prop := ∀ h : ℕ, 4 ≤ h → 3 ∣ h → Odd h →
  let n := 2*h
  ∀ b : ℕ → ℤ, (∀ i < n, b i = 1) →
    (∀ i, n ≤ i → i < 2*n → b i = ∑ j ∈ Icc 1 h, b (i-j)*b (i-n+j)) →
    let third := (∑ j ∈ Icc 1 h, b (2*n-j)*b (n+j)) / 3
    let tail := ∑ j ∈ Icc 2 h, b (2*n+1-j)*b (n+1+j)
    (h : ℤ)/3 ∣ third → ¬ (2*(h : ℤ)-1) ∣ tail-6*third

private lemma positive_sum {R : Type*} [AddCommMonoid R] (h : ℕ) (f : ℕ → R) :
    (∑ j ∈ Icc 1 h, f j) = ∑ j ∈ range h, f (j + 1) := by
  have eq : Icc 1 h = (range h).image (fun j => j + 1) := by
    ext j
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro hj
      exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [eq, sum_image]
  exact fun _ _ _ _ hab => Nat.add_right_cancel hab

private lemma window (w : ℕ → ZMod 3) (h N : ℕ) :
    (∑ j ∈ Icc 1 h, w (N + 1 - j)) + w (N - h) =
    (∑ j ∈ Icc 1 h, w (N - j)) + w N := by
  rw [positive_sum, positive_sum]
  simpa using (sum_range_succ (fun j => w (N - j)) h).symm.trans
    (sum_range_succ' (fun j => w (N - j)) h)

private lemma split_last {R : Type*} [AddCommMonoid R] (h : ℕ) (hh : 0 < h) (f : ℕ → R) :
    (∑ j ∈ range h, f j) = (∑ j ∈ range (h - 1), f j) + f (h - 1) := by
  cases h with
  | zero => omega
  | succ h => simpa using sum_range_succ f h

private lemma split_first {R : Type*} [AddCommMonoid R] (h : ℕ) (hh : 0 < h) (f : ℕ → R) :
    (∑ j ∈ range h, f j) = (∑ j ∈ range (h - 1), f (j + 1)) + f 0 := by
  cases h with
  | zero => omega
  | succ h => simpa using sum_range_succ' f h

/-- If 3 divides the half-order, the numerator at index 4h is -1 modulo 3
    when h is even and 0 modulo 3 when h is odd. -/
theorem boundary_mod_three (h : ℕ) (hh : 4 ≤ h) (h3 : 3 ∣ h) (w : ℕ → ZMod 3)
    (initial : ∀ i < 2*h, w i = 1)
    (rule : ∀ i, 2*h ≤ i → i < 2*(2*h) →
      w i = ∑ j ∈ Icc 1 h, w (i-j) * w (i-2*h+j)) :
    (∑ j ∈ Icc 1 h, w (2*(2*h)-j) * w (2*h+j)) = (if Even h then -1 else 0) := by
  have hzero : (h : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff h 3).2 h3
  have bzero : w (2*h) = 0 := by
    rw [rule _ (by omega) (by omega)]
    calc
      _ = ∑ j ∈ Icc 1 h, (1 : ZMod 3) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨lo, hi⟩ := mem_Icc.mp hj
        rw [initial _ (by omega), initial _ (by omega), one_mul]
      _ = 0 := by simpa [Nat.card_Icc] using hzero
  -- Up to the midpoint the right factor is 1. At the midpoint the sole
  -- exception has left factor w (2*h) = 0 and contributes zero either way.
  have linear (s : ℕ) (hs : s ≤ h) :
      w (2*h+s) = ∑ j ∈ Icc 1 h, w (2*h+s-j) := by
    rw [rule _ (by omega) (by omega)]
    apply sum_congr rfl
    intro j hj
    obtain ⟨lo, hi⟩ := mem_Icc.mp hj
    by_cases bound : s+j < 2*h
    · rw [initial (2*h+s-2*h+j) (by omega), mul_one]
    · rw [show 2*h+s-j = 2*h by omega, bzero, zero_mul]
  have step (s : ℕ) (hs : s < h) :
      w (2*h+(s+1)) = 2*w (2*h+s)-1 := by
    have eq := window w h (2*h+s)
    rw [← linear s (by omega), show 2*h+s+1 = 2*h+(s+1) by omega,
      ← linear (s+1) (by omega), initial (2*h+s-h) (by omega)] at eq
    linear_combination eq
  have pattern (s : ℕ) (hs : s ≤ h) :
      w (2*h+s) = if Even s then 0 else -1 := by
    induction s with
    | zero => simpa using bzero
    | succ s ih =>
      rw [step s (by omega), ih (by omega)]
      by_cases he : Even s <;> simp [Nat.even_add_one, he]
      decide
  have period (j : ℕ) (hj : j+2 ≤ h) : w (2*h+(j+2)) = w (2*h+j) := by
    rw [pattern _ hj, pattern j (by omega)]
    simp only [show Even (j+2) ↔ Even j by simp only [Nat.even_iff]; omega]
  -- Shifting the numerator sum by two matches the previous term, except
  -- for its last square. All of the shared summands then cancel.
  let middle := ∑ j ∈ range (h-1), w (2*(2*h)-(j+2)) * w (2*h+j)
  have previous : w (2*(2*h)-1) = middle + w (2*h+(h-1))^2 := by
    rw [rule _ (by omega) (by omega), positive_sum]
    calc
      _ = ∑ j ∈ range h, w (2*(2*h)-(j+2)) * w (2*h+j) := by
        apply sum_congr rfl
        intro j _
        congr 2 <;> omega
      _ = middle + w (2*h+(h-1))^2 := by
        rw [split_last h (by omega)]
        change middle + w (2*(2*h)-(h-1+2)) * w (2*h+(h-1)) = _
        rw [show 2*(2*h)-(h-1+2) = 2*h+(h-1) by omega, pow_two]
  rw [positive_sum, split_first h (by omega)]
  have shared : (∑ j ∈ range (h-1),
      w (2*(2*h)-(j+1+1)) * w (2*h+(j+1+1))) = middle := by
    apply sum_congr rfl
    intro j hj
    rw [period j (by have := mem_range.mp hj; omega)]
  rw [shared]
  have one : w (2*h+1) = -1 := by simpa using pattern 1 (by omega)
  change middle + w (2*(2*h)-1) * w (2*h+1) = _
  rw [one, previous, pattern (h-1) (by omega)]
  have flip : Even (h-1) ↔ ¬ Even h := by
    simp only [Nat.even_iff]
    omega
  by_cases even : Even h <;> simp [flip, even]

private theorem integer_boundary (h : ℕ) (hh : 4 ≤ h) (h3 : 3 ∣ h) (b : ℕ → ℤ)
    (initial : ∀ i < 2*h, b i = 1)
    (rule : ∀ i, 2*h ≤ i → i < 2*(2*h) →
      b i = ∑ j ∈ Icc 1 h, b (i-j)*b (i-2*h+j)) :
    ((∑ j ∈ Icc 1 h, b (2*(2*h)-j)*b (2*h+j) : ℤ) : ZMod 3) =
      (if Even h then -1 else 0) := by
  let w : ℕ → ZMod 3 := fun i => (b i : ZMod 3)
  have init (i : ℕ) (hi : i < 2*h) : w i = 1 := by simp [w, initial i hi]
  have recW (i : ℕ) (lo : 2*h ≤ i) (hi : i < 2*(2*h)) :
      w i = ∑ j ∈ Icc 1 h, w (i-j)*w (i-2*h+j) := by
    simpa [w] using congrArg (fun z : ℤ => (z : ZMod 3)) (rule i lo hi)
  simpa [w] using boundary_mod_three h hh h3 w init recW

/-- In the original rational Somos recurrence, every order divisible by 12
    has its first noninteger exactly at twice the order (indices start at zero). -/
theorem first_noninteger_at_twice_order (n : ℕ) (hn : 8 ≤ n) (hn12 : 12 ∣ n)
    (seq : ℕ → ℚ) (init : ∀ i < n, seq i = 1)
    (rule : ∀ i, n ≤ i → seq i =
      (∑ j ∈ Icc 1 (n/2), seq (i-j)*seq (i-n+j)) / seq (i-n)) :
    (¬ ∃ z : ℤ, seq (2*n) = z) ∧ (∀ i < 2*n, ∃ z : ℤ, seq i = z) := by
  let h := n/2
  obtain ⟨k, hk⟩ := hn12
  have order : n = 2*h := by dsimp [h]; omega
  have h3 : 3 ∣ h := ⟨2*k, by dsimp [h]; omega⟩
  have even : Even h := ⟨3*k, by dsimp [h]; omega⟩
  let b (i : ℕ) := (seq i).num
  -- Every denominator before index 2n belongs to the initial block of ones.
  have castBlock (i : ℕ) : i < 2*n → (b i : ℚ) = seq i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases low : i < n
      · simp [b, init i low]
      · let total : ℤ := ∑ j ∈ Icc 1 h, b (i-j)*b (i-n+j)
        have castTotal : (total : ℚ) = seq i := by
          rw [rule i (by omega), init (i-n) (by omega), div_one]
          dsimp only [total]
          push_cast
          apply sum_congr rfl
          intro j hj
          obtain ⟨lo, up⟩ := mem_Icc.mp hj
          rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
        dsimp only [b]
        rw [← castTotal]
        simp
  have bInit (i : ℕ) (hi : i < 2*h) : b i = 1 := by
    simp [b, init i (by omega)]
  have bRule (i : ℕ) (lo : 2*h ≤ i) (hi : i < 2*(2*h)) :
      b i = ∑ j ∈ Icc 1 h, b (i-j)*b (i-2*h+j) := by
    rw [← order]
    apply Rat.intCast_injective
    push_cast
    rw [castBlock i (by omega), rule i (by omega), init (i-n) (by omega), div_one]
    apply sum_congr rfl
    intro j hj
    obtain ⟨jl, ju⟩ := mem_Icc.mp hj
    rw [castBlock _ (by omega), castBlock _ (by omega)]
  let first : ℤ := ∑ j ∈ Icc 1 h, b (2*n-j)*b (n+j)
  have castFirst : (first : ℚ) = ∑ j ∈ Icc 1 h, seq (2*n-j)*seq (n+j) := by
    dsimp only [first]
    push_cast
    apply sum_congr rfl
    intro j hj
    obtain ⟨jl, ju⟩ := mem_Icc.mp hj
    rw [castBlock _ (by omega), castBlock _ (by omega)]
  have atN : seq n = (h : ℚ) := by
    rw [rule n le_rfl, Nat.sub_self, init 0 (by omega), div_one]
    calc
      _ = ∑ j ∈ Icc 1 h, (1 : ℚ) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨jl, ju⟩ := mem_Icc.mp hj
        rw [init (n-j) (by omega), init (0+j) (by omega), one_mul]
      _ = _ := by simp [Nat.card_Icc]
  refine ⟨?_, fun i hi => ⟨b i, (castBlock i hi).symm⟩⟩
  rintro ⟨z, hz⟩
  have divEq := rule (2*n) (by omega)
  rw [show 2*n-n = n by omega, ← castFirst, atN, hz] at divEq
  have firstEq : first = (h : ℤ)*z := by
    apply Rat.intCast_injective
    push_cast
    have nonzero : (h : ℚ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    linear_combination -((eq_div_iff nonzero).mp divEq)
  have residue := integer_boundary h (by omega) h3 b bInit bRule
  rw [← order, if_pos even] at residue
  change (first : ZMod 3) = -1 at residue
  have hd : (3 : ℤ) ∣ (h : ℤ) := by exact_mod_cast h3
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd first 3).2 (hd.trans ⟨z, firstEq⟩)
  exact (by decide : (-1 : ZMod 3) ≠ 0) (residue.symm.trans zero)

private lemma cancel_three {d x : ℤ} (hd : 3 ∣ d) (hx : d ∣ x) : d/3 ∣ x/3 := by
  obtain ⟨a, rfl⟩ := hd
  obtain ⟨b, rfl⟩ := hx
  refine ⟨b, ?_⟩
  simp [mul_assoc]

theorem main : H1 → H2 → OMA.R_oeis_a030127_R1.H1 := by
  intro coprimeCase oddCase h hh
  dsimp only
  intro b initial rule
  by_cases h3 : 3 ∣ h
  · let first := ∑ j ∈ Icc 1 h, b (2*(2*h)-j)*b (2*h+j)
    let tail := ∑ j ∈ Icc 2 h, b (2*(2*h)+1-j)*b (2*h+1+j)
    change ¬ ((h : ℤ) ∣ first ∧ (2*(h : ℤ)-1) ∣ tail-2*first)
    have mod3 := integer_boundary h hh h3 b initial rule
    change (first : ZMod 3) = (if Even h then -1 else 0) at mod3
    have hd : (3 : ℤ) ∣ (h : ℤ) := by exact_mod_cast h3
    rintro ⟨hfirst, htail⟩
    by_cases even : Even h
    · rw [if_pos even] at mod3
      have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd first 3).2 (hd.trans hfirst)
      exact (by decide : (-1 : ZMod 3) ≠ 0) (mod3.symm.trans zero)
    · rw [if_neg even] at mod3
      have factor := (ZMod.intCast_zmod_eq_zero_iff_dvd first 3).1 mod3
      have scaled : tail-6*(first/3) = tail-2*first := by omega
      apply oddCase h hh h3 (Nat.not_even_iff_odd.mp even) b initial rule (cancel_three hd hfirst)
      change (2*(h : ℤ)-1) ∣ tail-6*(first/3)
      rwa [scaled]
  · exact coprimeCase h hh h3 b initial rule

end OMA.R_oeis_a030127_R1_H1_R1
