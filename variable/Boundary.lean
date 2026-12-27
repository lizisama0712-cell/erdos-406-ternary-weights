import Margins

/-! # 用有限长度的边界项控制所有无法继续递归的分组 -/

namespace FreeShift
open Finset Ternary Ternary.Weighted

variable {b L D : ℝ} {s : ℕ → ℝ} {j : ℕ}

theorem width_big (hb : 1 ≤ b) (hs : Valid b s) (j : ℕ) :
    409*b ≤ width (s 0) j := by
  have hn : 0 ≤ s 0 := by linarith [hs.1]
  have h := le_mul_of_one_le_right (show 0 ≤ 8/5*s 0 by positivity)
    (one_le_pow₀ (show (1:ℝ) ≤ 5/2 by norm_num) (n := j))
  unfold width
  linarith [hs.1]

theorem radius_small (hb : 1 ≤ b) (hs : Valid b s) (j m : ℕ) (hm : 2 ≤ m) :
    radius b (s 0) (s j) j m < 5*(m:ℝ)*width (s 0) j := by
  have hd := width_big hb hs j
  have h0 : 0 ≤ s 0 := by linarith [hs.1]
  have hu : s j ≤ 5/8 * width (s 0) j := by
    have h := (hs.2 j).2.trans (mul_le_mul_of_nonneg_right (inflation_bounds j).2.2 h0)
    unfold width
    linarith
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(m:ℝ)+1 by linarith)
  have hq := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) m)
  have hy := mul_le_mul_of_nonneg_left hm' (show 0 ≤ width (s 0) j by linarith)
  unfold radius height
  linarith

/-- 只需一个未碰到边界的半径，便可对当前试验的局部秩给出下界。 -/
theorem terminal_rank {N : ℝ → ℕ} (hb : 1 ≤ b) (hs : Valid b s)
    (hpos : ∀ u : ℝ, 256*b ≤ u → u < L → 0 < N u)
    (hd : 1024*width (s 0) j ≤ L)
    (hbdy : ¬∀ i, after b s j i < L)
    (success : Success b (s 0) (s j) j N) :
    L/(16*width (s 0) j) ≤ discount j * (N (s j):ℝ) := by
  push Not at hbdy
  obtain ⟨i,hi⟩ := hbdy
  have hl := strips_bounds (tier j) i
  have h1 := radius_small hb hs j _ (hl.1.trans hl.2.1)
  unfold after at hi
  let d := width (s 0) j
  have hp : 0 < d := by unfold d; linarith [width_big hb hs j]
  have hc : L < 5*(limit (tier j):ℝ)*d := by
    exact (hi.trans_lt h1).trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl.2.2) (by norm_num)) hp.le)
  change 1024*d ≤ L at hd
  have ht : tier j ≠ 0 := by
    intro h
    rw [limit,ite_eq_left h] at hc
    norm_num at hc
    linarith
  let m := ⌊L/(6*d)⌋₊
  have hL : 0 < L := by linarith
  have ha : (m:ℝ)*(6*d) ≤ L :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hz : L < ((m:ℝ)+1)*(6*d) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hm : 2 ≤ m := by
    by_contra! e
    have hm' : (m:ℝ) < 2 := by exact_mod_cast e
    nlinarith
  have hm' : m ≤ limit (tier j) := by
    by_contra! e
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.le) hp.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp.le]
  have hu : radius b (s 0) (s j) j m < L := by
    refine (radius_small hb hs j m hm).trans_le ?_
    change 5*(m:ℝ)*d ≤ L
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp.le]
  have hlo : 256*b ≤ radius b (s 0) (s j) j m := by
    have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    have h3 : 256*b ≤ s j := hs.1.trans (hs.2 j).1
    have h4 : 0 ≤ height b (s 0) j := by unfold height; change 0 ≤ 16/25*(5/2)*d+b; linarith
    unfold radius
    nlinarith
  have hN : (1:ℝ) ≤ N (radius b (s 0) (s j) j m) := by
    exact_mod_cast hpos _ hlo hu
  have h := success m hm hm'
  rw [factor,ite_eq_right ht] at h
  have hx : ((m:ℝ)+1)/2 ≤ N (s j) :=
    le_trans (le_mul_of_one_le_right (by positivity) hN) h
  refine le_trans ?_ (mul_le_mul (discount_bounds j).1 hx (by positivity)
    (by linarith [(discount_bounds j).1]))
  change L/(16*d) ≤ _
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- 按指数间距计数。全体指数在长度 L/1024 的区间中。 -/
theorem separated_count {E : Finset ℕ} (hp : 0 < D) (hd : 1024*D ≤ L)
    (span : ∀ x ∈ E, ∀ y ∈ E, x < y → 1024*((y-x:ℕ):ℝ) ≤ L)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x < y → ⌈D⌉₊ ≤ y-x) :
    (E.card:ℝ) ≤ L/D := by
  have hL : 0 < L := by linarith
  let C := ⌈L/(512*D)⌉₊
  have hc : 0 < C := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨F,hF,hgap,_,cnt⟩ := Adaptive.exists_packing E ⌈D⌉₊ C (Nat.ceil_pos.mpr hp) hc sep
  have hxy (x) (hx : x ∈ F) (y) (hy : y ∈ F) (h : x < y) : False := by
    have h1 := span x (hF hx) y (hF hy) h
    have h2 := Nat.cast_le (α := ℝ) |>.mpr (hgap x hx y hy h)
    rw [Nat.cast_mul] at h2
    have h3 := mul_le_mul (Nat.le_ceil (L/(512*D))) (Nat.le_ceil D) hp.le (by positivity)
    have h4 := h3.trans h2
    field_simp at h4
    linarith
  have hf : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact le_antisymm (le_of_not_gt (hxy y hy x hx)) (le_of_not_gt (hxy x hx y hy))
  refine le_trans (Nat.cast_le.mpr (cnt.trans (mul_le_of_le_one_right (Nat.zero_le C) hf))) ?_
  have h5 : (C:ℝ) < L/(512*D)+1 := Nat.ceil_lt_add_one (by positivity)
  apply h5.le.trans
  field_simp
  linarith

/-- 各终止组按其宽度的几何级数求和。 -/
theorem width_sum {u : ℝ} (hu : 0 < u) (hL : 0 < L) (J : Finset ℕ)
    (bound : ∀ i ∈ J, 1024*width u i ≤ L) :
    ∑ i ∈ J, 256*width u i / L ≤ 1 := by
  by_cases hn : J.Nonempty
  · let j := J.max' hn
    have h := bound j (max'_mem J hn)
    have hs : J ⊆ range (j+1) :=
      fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi))
    have he (m : ℕ) : ∑ i ∈ range (m+1), width u i ≤ 2*width u m := by
      induction m with
      | zero =>
        rw [sum_range_succ,sum_range_zero,zero_add]
        unfold width
        linarith [show 0 < 8/5*u*(5/2:ℝ)^0 by positivity]
      | succ m ih =>
        rw [sum_range_succ]
        have ew : width u (m+1) = 5/2*width u m := by unfold width; rw [pow_succ]; ring
        linarith [show 0 < width u m by unfold width; positivity]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,← mul_sum,← div_eq_mul_inv,div_le_iff₀ hL]
    have ha := (sum_le_sum_of_subset_of_nonneg (f := width u) hs
      (fun i _ _ => by unfold width; positivity)).trans (he j)
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    norm_num

#print axioms terminal_rank
#print axioms separated_count
#print axioms width_sum

end FreeShift
