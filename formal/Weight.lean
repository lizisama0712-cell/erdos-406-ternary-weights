import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Parity

/-!
# 平衡三进制的截断与等比段
这里的定理不依赖数值枚举，也不假设 Erdős 猜想。
-/

namespace Ternary406

/-- 三种余数采用 -1, 0, 1，权重按非零位计。 -/
def wt (x : ℤ) : ℕ :=
  if x = 0 then 0 else (x - 3 * ((x + 1) / 3)).natAbs + wt ((x + 1) / 3)
termination_by x.natAbs
decreasing_by omega

@[simp] theorem wt_zero : wt 0 = 0 := by rw [wt, if_pos rfl]

theorem wt_digit (q d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1) :
    wt (d + 3*q) = d.natAbs + wt q := by
  by_cases h : d + 3*q = 0
  · have hd0 : d = 0 := by omega
    have hq0 : q = 0 := by omega
    simp [hd0, hq0]
  have hq : (d + 3*q + 1) / 3 = q := by omega
  rw [wt, if_neg h, hq, add_sub_cancel_right]

theorem wt_small (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1) : wt d = d.natAbs := by
  simpa using wt_digit 0 d hd

@[simp] theorem wt_neg (x : ℤ) : wt (-x) = wt x := by
  by_cases h : x = 0
  · simp [h]
  let q := (x+1)/3
  let d := x-3*q
  have hd : -1 ≤ d ∧ d ≤ 1 := by dsimp [d,q]; omega
  have e : x = d+3*q := by dsimp [d]; omega
  have ih := wt_neg q
  calc
    wt (-x) = wt (-d+3*(-q)) := by congr 1; omega
    _ = (-d).natAbs + wt (-q) := wt_digit _ _ (by omega)
    _ = d.natAbs + wt q := by rw [Int.natAbs_neg, ih]
    _ = wt x := (wt_digit _ _ hd).symm.trans (congrArg wt e.symm)
termination_by x.natAbs
decreasing_by omega

theorem wt_one_add (x c : ℤ) (hc : -1 ≤ c ∧ c ≤ 1) :
    wt (x+c) ≤ wt x + c.natAbs := by
  by_cases h : x = 0
  · simp [h, wt_small c hc]
  let q := (x+1)/3
  let d := x-3*q
  have hd : -1 ≤ d ∧ d ≤ 1 := by dsimp [d,q]; omega
  have e : x = d+3*q := by dsimp [d]; omega
  have ex : wt x = d.natAbs + wt q := (congrArg wt e).trans (wt_digit q d hd)
  rw [ex]
  by_cases h1 : 1 < d+c
  · have ih := wt_one_add q 1 (by omega)
    rw [show x+c = (-1) + 3*(q+1) by omega, wt_digit _ _ (by omega)]
    omega
  by_cases h2 : d+c < -1
  · have ih := wt_one_add q (-1) (by omega)
    rw [show x+c = 1 + 3*(q+(-1)) by omega, wt_digit _ _ (by omega)]
    omega
  rw [show x+c = d+c+3*q by omega, wt_digit _ _ (by omega)]
  omega
termination_by x.natAbs
decreasing_by all_goals omega

theorem wt_add (x y : ℤ) : wt (x+y) ≤ wt x + wt y := by
  by_cases hy : y = 0
  · simp [hy]
  let p := (x+1)/3
  let q := (y+1)/3
  let d := x-3*p
  let e := y-3*q
  have hd : -1 ≤ d ∧ d ≤ 1 := by dsimp [d,p]; omega
  have he : -1 ≤ e ∧ e ≤ 1 := by dsimp [e,q]; omega
  have ex : x = d+3*p := by dsimp [d]; omega
  have ey : y = e+3*q := by dsimp [e]; omega
  have ih := wt_add p q
  calc
    wt (x+y) = wt (d+3*(p+q)+e) := by congr 1; omega
    _ ≤ wt (d+3*(p+q)) + e.natAbs := wt_one_add _ _ he
    _ = d.natAbs + wt (p+q) + e.natAbs := by rw [wt_digit _ _ hd]
    _ ≤ (d.natAbs + wt p) + (e.natAbs + wt q) := by omega
    _ = wt x + wt y := by rw [← wt_digit _ _ hd, ← wt_digit _ _ he, ← ex, ← ey]
termination_by y.natAbs
decreasing_by omega

@[simp] theorem wt_shift (k : ℕ) (u : ℤ) : wt (3^k*u) = wt u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    simpa [ih] using wt_digit (3^k*u) 0 (by omega)

theorem pow_odd (k : ℕ) : Odd ((3:ℤ)^k) := by
  exact Odd.pow (show Odd (3:ℤ) from ⟨1, by decide⟩)

/-- 在任意位次截断时，上下两部分的平衡权重相加。 -/
theorem wt_split (k : ℕ) (v q : ℤ)
    (hv : -(3:ℤ)^k < 2*v ∧ 2*v < 3^k) :
    wt (v+3^k*q) = wt v + wt q := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero] at hv
    simp [show v = 0 by omega]
  | succ k ih =>
    let u := (v+1)/3
    let d := v-3*u
    have hd : -1 ≤ d ∧ d ≤ 1 := by dsimp [d,u]; omega
    have ev : v = d + 3*u := by dsimp [d]; omega
    obtain ⟨j,hj⟩ := pow_odd k
    rw [pow_succ'] at hv
    have hu : -(3:ℤ)^k < 2*u ∧ 2*u < 3^k := by omega
    rw [show v+3^(k+1)*q = d + 3*(u+3^k*q) by rw [pow_succ', ev]; ring,
        wt_digit _ _ hd, ih u hu, ← add_assoc, ← wt_digit _ _ hd, ← ev]

theorem centered (k : ℕ) (x : ℤ) :
    ∃ v q : ℤ, (-(3:ℤ)^k < 2*v ∧ 2*v < 3^k) ∧ x = v + 3^k*q := by
  have hp : 1 ≤ (3:ℤ)^k := one_le_pow₀ (by decide)
  obtain ⟨j, hj⟩ := pow_odd k
  refine ⟨(x+j) % (3^k) - j, (x+j) / (3^k), ?_, ?_⟩
  · have h0 := Int.emod_nonneg (x+j) (show (3:ℤ)^k ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos (x+j) (show (0:ℤ) < 3^k by omega)
    omega
  · have := Int.emod_add_mul_ediv (x+j) (3^k)
    omega

private theorem same_center {x y M : ℤ} (hm : 0 < M)
    (hx : -M ≤ 2*x ∧ 2*x ≤ M) (hy : -M ≤ 2*y ∧ 2*y ≤ M)
    (h : y ≡ x [ZMOD M]) : x = y ∨ x = -y := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
  by_cases h0 : t = 0
  · rw [h0, mul_zero] at ht
    omega
  rcases lt_or_gt_of_ne h0 with hneg|hpos
  · have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hm.le
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) hm.le
    omega

private theorem fold_shortens (p v q s : ℤ) (hp : 3 ≤ p)
    (hs : s = 1 ∨ s = -1) (hv : -p < 2*v ∧ 2*v < p)
    (hbig : ¬ (-(p-s) ≤ 2*(v+p*q) ∧ 2*(v+p*q) ≤ p-s)) :
    (v+s*q).natAbs < (v+p*q).natAbs := by
  have : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hbig
    omega
  by_cases h1 : q = 1
  · simp only [h1, mul_one] at hbig ⊢
    omega
  by_cases h2 : q = -1
  · simp only [h2, mul_neg_one] at hbig ⊢
    omega
  rcases lt_or_gt_of_ne this with hq|hq
  · have he : p*q ≤ -p + q := by
      nlinarith [mul_nonneg (show 0 ≤ p-2 by omega) (show 0 ≤ -q-2 by omega)]
    rcases hs with rfl|rfl <;> simp only [neg_mul, one_mul] <;> omega
  · have he : p+q ≤ p*q := by
      nlinarith [mul_nonneg (show 0 ≤ p-2 by omega) (show 0 ≤ q-2 by omega)]
    rcases hs with rfl|rfl <;> simp only [neg_mul, one_mul] <;> omega

theorem wt_sign {s : ℤ} (hs : s = 1 ∨ s = -1) (x : ℤ) :
    wt (s*x) = wt x := by rcases hs with rfl|rfl <;> simp

/-- 模 3^k ± 1 的中心代表具有最小平衡权重。 -/
theorem centered_min (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (y x : ℤ) (hy : -(3^k-s) ≤ 2*y ∧ 2*y ≤ 3^k-s)
    (hc : y ≡ x [ZMOD 3^k-s]) : wt y ≤ wt x := by
  have hp : 3 ≤ (3:ℤ)^k := by
    simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) hk
  by_cases hx : -(3^k-s) ≤ 2*x ∧ 2*x ≤ 3^k-s
  · rcases same_center (by omega) hx hy hc with e|e <;> simp [e]
  obtain ⟨v,q,hv,eq⟩ := centered k x
  have shorter : (v+s*q).natAbs < x.natAbs := by
    rw [eq] at hx ⊢
    exact fold_shortens _ _ _ _ hp hs hv hx
  have hc' : y ≡ v+s*q [ZMOD 3^k-s] := by
    refine hc.trans (Int.modEq_iff_dvd.mpr ⟨-q, ?_⟩)
    rw [eq]
    ring
  have ih := centered_min k hk s hs y (v+s*q) hy hc'
  calc
    wt y ≤ wt (v+s*q) := ih
    _ ≤ wt v + wt (s*q) := wt_add _ _
    _ = wt x := by rw [wt_sign hs, eq, wt_split _ _ _ hv]
termination_by x.natAbs
decreasing_by exact shorter

theorem wt_sign_pow_shift (s : ℤ) (hs : s = 1 ∨ s = -1)
    (n j : ℕ) (x : ℤ) : wt ((s*3^j)^n*x) = wt x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc, wt_sign hs, wt_shift, ih]

private theorem wt_carry_le (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (r : ℕ) (a v c : ℤ) (hc : -(3^k-s) ≤ 2*c ∧ 2*c ≤ 3^k-s)
    (he : (3^k-s)*a = v + 3^r*c) : wt c ≤ wt v := by
  let z := s*3^(k-1)
  have h1 : z*3 ≡ 1 [ZMOD 3^k-s] := by
    refine Int.modEq_iff_dvd.mpr ⟨-s, ?_⟩
    dsimp [z]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    rcases hs with rfl | rfl <;> ring
  have h2 : 3^r*c ≡ -v [ZMOD 3^k-s] := by
    refine Int.modEq_iff_dvd.mpr ⟨-a, ?_⟩
    rw [mul_neg, he]
    ring
  have h3 := h2.mul_left (z^r)
  rw [← mul_assoc, ← mul_pow] at h3
  have h4 := ((h1.pow r).mul_right c).symm.trans h3
  rw [one_pow, one_mul] at h4
  have h5 := centered_min k hk s hs c _ hc h4
  dsimp [z] at h5
  rw [wt_sign_pow_shift s hs, wt_neg] at h5
  exact h5

/-- 在平衡三进制的任意截断处，两侧的乘积权重都不超过整体。
    乘数可为任意 3^k - 1 或 3^k + 1。 -/
theorem both_cuts (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (r : ℕ) (a t : ℤ) (ha : -(3:ℤ)^r < 2*a ∧ 2*a < 3^r) :
    let M := 3^k-s
    wt (M*a) ≤ wt (M*(a+3^r*t)) ∧ wt (M*t) ≤ wt (M*(a+3^r*t)) := by
  let M := 3^k-s
  have hp : 3 ≤ (3:ℤ)^k := by simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) hk
  have hm : 0 < M := by dsimp [M]; omega
  have h3 : 1 ≤ (3:ℤ)^r := one_le_pow₀ (by decide)
  obtain ⟨v,c,hv,he⟩ := centered r (M*a)
  have hc : -M ≤ 2*c ∧ 2*c ≤ M := by
    constructor
    · by_contra h
      have h1 := mul_le_mul_of_nonneg_left (show 2*c ≤ -M-1 by omega)
        (show (0:ℤ) ≤ 3^r by omega)
      have h2 := mul_lt_mul_of_pos_left ha.1 hm
      nlinarith
    · by_contra h
      have h1 := mul_le_mul_of_nonneg_left (show M+1 ≤ 2*c by omega)
        (show (0:ℤ) ≤ 3^r by omega)
      have h2 := mul_lt_mul_of_pos_left ha.2 hm
      nlinarith
  have hv' := wt_carry_le k hk s hs r a v c hc he
  have ht : wt c ≤ wt (c+M*t) := by
    apply centered_min k hk s hs c _ hc
    exact Int.modEq_iff_dvd.mpr ⟨t, by dsimp [M]; ring⟩
  have hl : wt (M*t) ≤ wt (c+M*t) + wt c := by
    simpa using wt_add (c+M*t) (-c)
  have hfull : M*(a+3^r*t) = v+3^r*(c+M*t) := by
    rw [mul_add, he]
    ring
  change wt (M*a) ≤ wt (M*(a+3^r*t)) ∧ wt (M*t) ≤ wt (M*(a+3^r*t))
  rw [hfull, wt_split _ _ _ hv, he, wt_split _ _ _ hv]
  omega

theorem double_block (k : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (b : ℤ) (hb : -(3:ℤ)^k < 2*b ∧ 2*b < 3^k) :
    wt ((3^k-s)*b) = 2 * wt b := by
  have hv : -(3:ℤ)^k < 2*(-(s*b)) ∧ 2*(-(s*b)) < 3^k := by
    rcases hs with rfl | rfl <;> simp only [neg_mul, one_mul] <;> omega
  rw [show (3^k-s)*b = -(s*b) + 3^k*b by ring, wt_split _ _ _ hv,
      wt_neg, wt_sign hs, two_mul]

/-- 任意连续 k 位的权重乘二都是原乘积权重的下界。 -/
theorem block_bound (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (r : ℕ) (a b t : ℤ) (ha : -(3:ℤ)^r < 2*a ∧ 2*a < 3^r)
    (hb : -(3:ℤ)^k < 2*b ∧ 2*b < 3^k) :
    2 * wt b ≤ wt ((3^k-s)*(a+3^r*(b+3^k*t))) := by
  rw [← double_block k s hs b hb]
  exact (both_cuts k hk s hs k b t hb).1.trans (both_cuts k hk s hs r a (b+3^k*t) ha).2

/-- sumBlock k s l 表示 1 + (s*3^k) + ... + (s*3^k)^(l-1)。 -/
def sumBlock (k : ℕ) (s : ℤ) : ℕ → ℤ
  | 0 => 0
  | l+1 => 1 + s*3^k*sumBlock k s l

theorem telescope (k : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) (l : ℕ) :
    (3^k-s)*sumBlock k s l = s*((s*3^k)^l-1) := by
  induction l with
  | zero => simp [sumBlock]
  | succ l ih =>
    rw [sumBlock, show (3^k-s)*(1+s*3^k*sumBlock k s l) =
        (3^k-s) + s*3^k*((3^k-s)*sumBlock k s l) by ring, ih, pow_succ]
    rcases hs with rfl | rfl <;> ring

theorem wt_segment (k : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (e : ℤ) (he : e = 1 ∨ e = -1) (i l : ℕ) :
    wt ((3^k-s)*(e*3^i*sumBlock k s l)) ≤ 2 := by
  have h1 : wt (1:ℤ) = 1 := wt_small _ (by omega)
  have hp : wt ((s*3^k)^l) = 1 := by
    simpa [h1] using wt_sign_pow_shift s hs l k 1
  have hb := wt_add ((s*3^k)^l) (-1)
  rw [wt_neg, h1, hp] at hb
  rw [show (3^k-s)*(e*3^i*sumBlock k s l) = e*(3^i*((3^k-s)*sumBlock k s l)) by ring,
      telescope k s hs, wt_sign he, wt_shift, wt_sign hs, sub_eq_add_neg]
  exact hb

/-- 每一段可任取起点、长度与整体符号，公比统一为 s*3^k。 -/
inductive Segments (k : ℕ) (s : ℤ) : ℕ → ℤ → Prop where
  | empty : Segments k s 0 0
  | add {n : ℕ} {x e : ℤ} (prev : Segments k s n x) (he : e = 1 ∨ e = -1)
      (i l : ℕ) : Segments k s (n+1) (x + e*3^i*sumBlock k s l)

theorem segments_bound (k : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    {n : ℕ} {x : ℤ} (h : Segments k s n x) :
    wt ((3^k-s)*x) ≤ 2*n := by
  induction h with
  | empty => simp
  | @add n x e _ he i l ih =>
    rw [mul_add]
    exact (wt_add _ _).trans (by have := wt_segment k s hs e he i l; omega)

/-- 算法中的截断淘汰条件。已选的低位 u 与尚未指定的高位 v
    拼合成 3^k-s 的倍数时，任意居中的同余代表给出剩余开销的下界。 -/
theorem prefix_cost (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (j : ℕ) (u v b : ℤ) (hu : -(3:ℤ)^j < 2*u ∧ 2*u < 3^j)
    (hb : -(3^k-s) ≤ 2*b ∧ 2*b ≤ 3^k-s)
    (hb' : b ≡ u [ZMOD 3^k-s]) (h : (3^k-s) ∣ u + 3^j*v) :
    wt u + wt b ≤ wt (u + 3^j*v) := by
  rw [wt_split _ _ _ hu]
  have hc : b ≡ -(3^j*v) [ZMOD 3^k-s] := by
    refine hb'.trans (Int.modEq_iff_dvd.mpr ?_)
    rw [show -(3^j*v)-u = -(u+3^j*v) by ring]
    obtain ⟨w, hw⟩ := h
    exact ⟨-w, by rw [hw, mul_neg]⟩
  have hw := centered_min k hk s hs b _ hb hc
  rw [wt_neg, wt_shift] at hw
  omega

#print axioms centered_min
#print axioms both_cuts
#print axioms block_bound
#print axioms segments_bound
#print axioms prefix_cost

end Ternary406
