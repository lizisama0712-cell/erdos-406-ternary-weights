import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # 三进制低位、空白块和同一整数的精确轨道 -/
namespace FreeShift
open Finset

def digit (n i : ℕ) : ℕ := 2^n / 3^i % 3

def low (n L : ℕ) : Finset ℕ := (range L).filter (fun i => digit n i ≠ 0)

theorem digit_list (x i : ℕ) :
    ((Nat.digits 3 x)[i]?).getD 0 = x/3^i%3 := by
  induction i generalizing x with
  | zero =>
    by_cases h : x = 0
    · simp [h]
    rw [Nat.digits_eq_cons_digits_div (by decide) h]
    simp
  | succ i ih =>
    by_cases h : x = 0
    · simp [h]
    rw [Nat.digits_eq_cons_digits_div (by decide) h,
        List.getElem?_cons_succ, ih, Nat.div_div_eq_div_mul, ← pow_succ']

theorem mod_succ (n j : ℕ) :
    2^n % 3^(j+1) = 2^n % 3^j + 3^j*digit n j := by
  have h := Nat.mod_add_div (2^n % (3^j*3)) (3^j)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
      Nat.mod_mul_right_div_self] at h
  rw [pow_succ]
  exact h.symm

theorem low_sum (n j : ℕ) :
    ∑ i ∈ low n j, digit n i * 3^i = 2^n % 3^j := by
  unfold low
  rw [sum_filter]
  simp only [ne_eq, ite_not]
  have h (i : ℕ) : (if digit n i = 0 then 0 else digit n i*3^i) = digit n i*3^i := by
    split <;> simp_all
  simp only [h]
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih => rw [sum_range_succ, ih, mod_succ, mul_comm (digit n j)]

theorem low_nonzero (n h : ℕ) (hh : 0 < h) : 0 < 2^n % 3^h := by
  have h3 : 3 ∣ (3:ℕ)^h := by simpa using pow_dvd_pow (3:ℕ) hh
  have h2 : 2^n%3 ≠ 0 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      omega
  rw [← Nat.mod_mod_of_dvd (2^n) h3] at h2
  omega

/-- 长度 L 的低位里至多 K 个非零位，取 K+1 个互不相交的块。 -/
theorem empty_block {n L K h : ℕ} (hh : 0 < h) (fit : (K+1)*h ≤ L)
    (hs : (low n L).card ≤ K) :
    ∃ b : ℕ, (b+1)*h ≤ L ∧ 2^n % 3^((b+1)*h) < 3^(b*h) := by
  let occupied := (low n L).image (fun i => i/h)
  have hn : ¬ range (K+1) ⊆ occupied := by
    intro he
    have h1 := card_le_card he
    rw [card_range] at h1
    have h2 : occupied.card ≤ (low n L).card := card_image_le
    omega
  obtain ⟨b,hb,hout⟩ := not_subset.mp hn
  rw [mem_range] at hb
  have hfit := (Nat.mul_le_mul_right h (show b+1 ≤ K+1 by omega)).trans fit
  have hz (i : ℕ) (hl : b*h ≤ i) (hi : i < (b+1)*h) : digit n i = 0 := by
    by_contra hd
    have eq : i/h = b := by
      have h1 := (Nat.le_div_iff_mul_le hh).mpr hl
      have h2 := (Nat.div_lt_iff_lt_mul hh).mpr hi
      omega
    exact hout (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hd⟩,eq⟩)
  have he (d : ℕ) (hd : d ≤ h) : 2^n%3^(b*h+d) = 2^n%3^(b*h) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, mod_succ, hz _ (by omega) (by rw [Nat.add_mul]; omega),
        mul_zero, add_zero]
      exact ih (by omega)
  refine ⟨b,hfit,?_⟩
  rw [Nat.add_mul, one_mul, he _ le_rfl]
  exact Nat.mod_lt _ (by positivity)

/-- 以最小指数为锚点，空白块防止乘法影响截断处。 -/
theorem fixed_block {x n b h : ℕ} (hx : x ≤ n) (hv : n-x < h)
    (gap : 2^x % 3^((b+1)*h) < 3^(b*h)) :
    2^n % 3^((b+1)*h) = (2^x % 3^((b+1)*h)) * 2^(n-x) := by
  have hp : (2:ℕ)^(n-x) ≤ 3^h :=
    (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) _).trans
      (Nat.pow_le_pow_right (by decide) hv.le)
  have hl := (Nat.mul_lt_mul_of_pos_right gap (by positivity : 0 < 2^(n-x))).trans_le
    (Nat.mul_le_mul_left _ hp)
  rw [← pow_add, ← Nat.succ_mul] at hl
  conv_lhs => rw [← Nat.add_sub_of_le hx, pow_add, ← Nat.mod_mul_mod]
  exact Nat.mod_eq_of_lt hl

#print axioms empty_block
#print axioms fixed_block

end FreeShift
