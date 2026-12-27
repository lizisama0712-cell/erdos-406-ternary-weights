import Local

/-! # 乘积低位的确切代价
D = 1 - s*3^k，M = 3^k - s。下列引理说明两种有限搜索为何一致。
-/

namespace Ternary406

/-- D 有一个显式的模 3^j 乘法逆元。 -/
theorem shift_inverse (k : ℕ) (hk : 0 < k) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (j : ℕ) :
    (1-s*3^k)*sumBlock k s j ≡ 1 [ZMOD 3^j] := by
  have tel := telescope k s hs j
  have he : (1-s*3^k)*sumBlock k s j = 1-(s*3^k)^j := by
    rcases hs with rfl|rfl
    · linear_combination -1 * tel
    · linear_combination tel
  refine Int.modEq_iff_dvd.mpr ?_
  rw [he, sub_sub_cancel, mul_pow, ← pow_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow (3:ℤ) (by nlinarith)) _

private theorem rotated_minimum (k : ℕ) (hk : 0 < k) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (j : ℕ) (c b : ℤ)
    (hc : -(3^k-s) ≤ 2*c ∧ 2*c ≤ 3^k-s)
    (hb : -(3^k-s) ≤ 2*b ∧ 2*b ≤ 3^k-s)
    (eq : b ≡ -(3^j*c) [ZMOD 3^k-s]) : wt b = wt c := by
  have f := centered_min k hk s hs b _ hb eq
  rw [wt_neg,wt_shift] at f
  let z := s*3^(k-1)
  have hz : z*3 ≡ 1 [ZMOD 3^k-s] := by
    refine Int.modEq_iff_dvd.mpr ⟨-s, ?_⟩
    dsimp [z]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    rcases hs with rfl|rfl <;> ring
  have eq' := (eq.neg.mul_left (z^j))
  rw [neg_neg, ← mul_assoc, ← mul_pow] at eq'
  have r := eq'.trans ((hz.pow j).mul_right c)
  rw [one_pow,one_mul] at r
  have g := centered_min k hk s hs c _ hc r.symm
  dsimp [z] at g
  rw [wt_sign_pow_shift s hs, wt_neg] at g
  omega

/-- v 是长度 j 的输入，p 是 D*v 的长度 j 低位，b 是 p 模 M 的居中代表。
    因而给 p 补足一个 M 倍数的最低总代价恰是 wt(M*v)。 -/
theorem exact_prefix_cost (k : ℕ) (hk : 0 < k) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (j : ℕ) (v p c b : ℤ)
    (hv : -(3:ℤ)^j < 2*v ∧ 2*v < 3^j)
    (hp : -(3:ℤ)^j < 2*p ∧ 2*p < 3^j)
    (he : (1-s*3^k)*v = p + 3^j*c)
    (hb : -(3^k-s) ≤ 2*b ∧ 2*b ≤ 3^k-s)
    (hm : b ≡ p [ZMOD 3^k-s]) :
    wt p + wt b = wt ((3^k-s)*v) := by
  let M := 3^k-s
  have hM : 0 < M := by
    have : 3 ≤ (3:ℤ)^k := by simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) hk
    dsimp [M]; omega
  have h3 : 0 < (3:ℤ)^j := by positivity
  have ha : (1-s*3^k)*v = M*(-(s*v)) := by
    dsimp [M]
    rcases hs with rfl | rfl <;> ring
  rw [ha] at he
  have hu : -(3:ℤ)^j < 2*(-(s*v)) ∧ 2*(-(s*v)) < 3^j := by
    rcases hs with rfl | rfl <;> simp only [neg_mul,one_mul] <;> omega
  have hc : -M ≤ 2*c ∧ 2*c ≤ M := by
    constructor
    · by_contra h
      have h1 := mul_le_mul_of_nonneg_left (show 2*c ≤ -M-1 by omega) h3.le
      have h2 := mul_lt_mul_of_pos_left hu.1 hM
      nlinarith
    · by_contra h
      have h1 := mul_le_mul_of_nonneg_left (show M+1 ≤ 2*c by omega) h3.le
      have h2 := mul_lt_mul_of_pos_left hu.2 hM
      nlinarith
  have he' : b ≡ -(3^j*c) [ZMOD 3^k-s] := by
    refine hm.trans (Int.modEq_iff_dvd.mpr ⟨s*v, ?_⟩)
    change -(3^j*c)-p = M*(s*v)
    linear_combination he
  have hw := rotated_minimum k hk s hs j c b hc hb he'
  have hq := congrArg wt he
  rw [wt_split j p c hp, show M*(-(s*v)) = -(s*((3^k-s)*v)) by dsimp [M]; ring,
      wt_neg, wt_sign hs] at hq
  omega

#print axioms shift_inverse
#print axioms exact_prefix_cost

end Ternary406
