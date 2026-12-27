import Ternary.Weighted.Step
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# 在 999/100 次幂下保留严格的收缩
The schedule comes from Ternary.Weighted.Budget, © 2026 Jorge Camarero Vera.
See NOTICE.md. This proof uses rational upper bounds for hundredth roots
and a separate telescoping estimate at the nonintegral exponent.
-/

namespace FreeShift
open Finset Ternary.Weighted

noncomputable def alpha : ℝ := 999/100

theorem alpha_pos : 0 < alpha := by norm_num [alpha]

noncomputable def fee (g : ℕ) : ℝ := 1/(gain g)^alpha

theorem fee_nonneg (g : ℕ) : 0 ≤ fee g :=
  div_nonneg zero_le_one (Real.rpow_nonneg (gain_pos g).le _)

private theorem fee_eq (g : ℕ) :
    fee g = (gain g)^(1/100:ℝ)/(gain g)^10 := by
  have h : alpha = (↑(10:ℕ):ℝ) - 1/100 := by norm_num [alpha]
  unfold fee
  rw [h,Real.rpow_sub (gain_pos g),Real.rpow_natCast,one_div, inv_div]

private theorem small_root {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y^100) :
    x^(1/100:ℝ) ≤ y := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy (by decide : (100:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast hx]
  norm_num
  exact h

private theorem tail_root {x : ℝ} (hx : 11/2 ≤ x) : x^(1/100:ℝ) ≤ x/5 := by
  have hp : 0 < x := by linarith
  apply small_root hp.le (by positivity)
  rw [div_pow, le_div_iff₀ (by norm_num),show (100:ℕ) = 1+99 by decide,pow_add x,pow_one]
  have hb : (5:ℝ)^(1+99) ≤ (11/2:ℝ)^99 := by norm_num
  exact mul_le_mul_of_nonneg_left (hb.trans (pow_le_pow_left₀ (by norm_num) hx _)) hp.le

private noncomputable def major (g : ℕ) : ℝ :=
  allowance g * (if g ≤ 7 then 101/100 else 102/100) / (gain g)^10

private theorem head_bound (g : ℕ) (hg : g < 13) :
    (allowance g:ℝ)*fee g ≤ major g := by
  rw [fee_eq,← mul_div_assoc,major]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _)) (pow_nonneg (gain_pos g).le _)
  have hg' : (g:ℝ) ≤ 12 := by exact_mod_cast (show g ≤ 12 by omega)
  split_ifs with h
  · have h' : (g:ℝ) ≤ 7 := by exact_mod_cast h
    have hb : gain g ≤ 5/2 := by
      unfold gain
      split_ifs <;> norm_num1
      linarith
    exact small_root (gain_pos g).le (by norm_num) (hb.trans (by norm_num))
  · have hb : gain g ≤ 5 := by
      unfold gain
      split_ifs <;> norm_num1
      linarith
    exact small_root (gain_pos g).le (by norm_num) (hb.trans (by norm_num))

set_option maxHeartbeats 1300000 in
private theorem first_groups :
    ∑ g ∈ range 13, major g ≤ 99724/100000 := by
  norm_num [sum_range_succ,major,gain,allowance]

private theorem tail_real (x : ℝ) (hx : 13 ≤ x) :
    (25+2*x)*6*(x-3) * (((x-2)/2/5)/((x-2)/2)^10) ≤
      7/(400*(x-3)) - 7/(400*(x-2)) := by
  let h := x-2
  have ha : 0 < x-3 := by linarith
  have hb : 0 < x-2 := by linarith
  have hc : 11 ≤ h := by unfold h; linarith
  have hd : (25+2*x)*6*(x-3) ≤ 30*h^2 := by
    unfold h
    nlinarith [sq_nonneg (x-13)]
  have h6 : 1228800*(h-1) ≤ 7*h^6 := by
    have e : 11^5*(h-11) ≤ h^5*(h-11) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hc _) (by linarith)
    have e' : 11^4*(h-11) ≤ h^4*(h-11) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hc _) (by linarith)
    have e'' : (11:ℝ)^4 ≤ h^4 := pow_le_pow_left₀ (by norm_num) hc _
    linarith
  calc
    _ ≤ (30*h^2) * (((x-2)/2/5)/((x-2)/2)^10) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = 3072/h^7 := by unfold h; field_simp; ring
    _ ≤ 7/(400*(x-3)*(x-2)) := by
      have hh : 0 < h := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [show x-3 = h-1 by unfold h; ring, show x-2 = h by rfl]
      linarith [mul_le_mul_of_nonneg_right h6 hh.le]
    _ = _ := by field_simp; ring

private theorem tail_bound (g : ℕ) (hg : 13 ≤ g) :
    (allowance g:ℝ)*fee g ≤ 7/(400*((g:ℝ)-3)) - 7/(400*((g:ℝ)-2)) := by
  have e : gain g = ((g:ℝ)-2)/2 := by unfold gain; split_ifs <;> first | rfl | omega
  have q : (allowance g:ℝ) = (25+2*(g:ℝ))*6*((g:ℝ)-3) := by
    unfold allowance
    split_ifs <;> try omega
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    rfl
  have h : (13:ℝ) ≤ g := by exact_mod_cast hg
  rw [fee_eq]
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (tail_root (x:=gain g) (by rw [e]; linarith))
      (pow_nonneg (gain_pos g).le (10:ℕ))) (Nat.cast_nonneg _)) ?_
  rw [e,q]
  exact tail_real g h

private theorem total_bound (n : ℕ) (hn : 13 ≤ n) :
    ∑ g ∈ range n, (allowance g:ℝ)*fee g ≤ 999/1000 - 7/(400*((n:ℝ)-3)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine (sum_le_sum (fun i hi => head_bound i (mem_range.mp hi))).trans ?_
    exact first_groups.trans (by norm_num)
  | succ n hn ih =>
    rw [sum_range_succ,Nat.cast_succ,show (n:ℝ)+1-3=(n:ℝ)-2 by ring]
    linarith [tail_bound n hn]

theorem trial_bound (J : Finset ℕ) :
    ∑ j ∈ J, (cost j:ℝ)*fee (group j) ≤ 999/1000 := by
  let G := J.image group
  let n := G.sup id + 13
  have hn : 13 ≤ n := by unfold n; omega
  have hs : G ⊆ range n := by
    intro i hi
    have h : i ≤ G.sup id := le_sup (f := id) hi
    exact mem_range.mpr (by unfold n; omega)
  have gt : (13:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ)-3 := by linarith
  have hc : ∀ j ∈ J, group j ∈ G := fun _ hj => mem_image_of_mem _ hj
  rw [← sum_fiberwise_of_maps_to hc]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (fee_nonneg i))).trans
    ((total_bound n hn).trans (sub_le_self _ (by positivity))))
  apply sum_le_sum
  intro g _
  have h := trial_budget J g
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (fee_nonneg g))
  rw [Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro j hj
  rw [(mem_filter.mp hj).2]

#print axioms trial_bound

end FreeShift
