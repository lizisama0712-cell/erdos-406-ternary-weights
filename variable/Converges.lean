import StrongCount
import Mathlib.Analysis.SpecificLimits.Normed

/-! # 对每个指数独立选择步长，最少错位数的负 21 次幂可求和 -/
namespace FreeShift
open Finset
open scoped Classical

theorem exists_budget (n : ℕ) : ∃ K, admissible K n :=
  ⟨distance 1 n, 1, by decide, le_rfl⟩

noncomputable def optimum (n : ℕ) := Nat.find (exists_budget n)

theorem optimum_spec (n : ℕ) :
    (∃ p : ℕ, 0 < p ∧ distance p n = optimum n) ∧
    ∀ p : ℕ, 0 < p → optimum n ≤ distance p n := by
  have min (p : ℕ) (hp : 0 < p) : optimum n ≤ distance p n :=
    Nat.find_min' (exists_budget n) ⟨p,hp,le_rfl⟩
  obtain ⟨p,hp,hh⟩ := Nat.find_spec (exists_budget n)
  exact ⟨⟨p,hp,le_antisymm hh (min p hp)⟩,min⟩

theorem optimum_pos (n : ℕ) : 0 < optimum n := by
  obtain ⟨p,hp,hd⟩ := (optimum_spec n).1
  rw [← hd]
  have hn : 0 ∈ low n 1 := mem_filter.mpr
    ⟨mem_range.mpr (by decide), (mem_filter.mp (support_bottom n)).2⟩
  exact (card_pos.mpr ⟨_,hn⟩).trans_le (low_le_distance hp)

noncomputable def ratio : ℝ := (2:ℝ)^alpha / 2^10

theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

theorem ratio_lt : ratio < 1 := by
  rw [ratio,div_lt_one (by norm_num : (0:ℝ) < 2^10)]
  have h := Real.rpow_lt_rpow_of_exponent_lt (x := (2:ℝ)) (by norm_num)
    (show alpha < (↑(10:ℕ):ℝ) by norm_num [alpha])
  rw [Real.rpow_natCast] at h
  exact h

noncomputable def band_price (j : ℕ) : ℝ := uniformConstant*((j:ℝ)+40)*ratio^j

theorem band_summable : Summable band_price := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖ratio‖ < 1 by rw [Real.norm_of_nonneg ratio_pos.le]; exact ratio_lt)
  have h2 := summable_geometric_of_lt_one ratio_pos.le ratio_lt
  have h := (h1.add (h2.mul_left 40)).mul_left uniformConstant
  convert h using 1
  ext j
  unfold band_price
  simp only [pow_one]
  ring

private theorem cancel_powers (j : ℕ) :
    uniformConstant * ((j:ℝ)+40) * ((2:ℝ)^j)^11 * ((2:ℝ)^j)^alpha / ((2:ℝ)^j)^21 =
      band_price j := by
  have he : ((2:ℝ)^j)^alpha = ((2:ℝ)^alpha)^j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (j:ℝ) alpha,
      Real.rpow_mul_natCast (by norm_num)]
  have he' : ((2:ℝ)^10)^j = ((2:ℝ)^j)^10 := by
    rw [← pow_mul,← pow_mul, mul_comm 10 j]
  rw [he,band_price,ratio,div_pow,he']
  field_simp

theorem one_band (E : Finset ℕ) (j : ℕ)
    (h : ∀ n ∈ E, Nat.log 2 (optimum n) = j) :
    ∑ n ∈ E, 1/(optimum n:ℝ)^21 ≤ band_price j := by
  have h1 (n : ℕ) (hn : n ∈ E) : 2^j ≤ optimum n := by
    rw [← h n hn]
    exact Nat.pow_log_le_self 2 (optimum_pos n).ne'
  have h2 (n : ℕ) (hn : n ∈ E) : admissible (2^(j+1)) n := by
    obtain ⟨p,hp,hd⟩ := (optimum_spec n).1
    refine ⟨p,hp,?_⟩
    rw [hd,← h n hn]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  calc
    _ ≤ ∑ _n ∈ E, 1 / ((2:ℝ)^j)^21 := by
      apply sum_le_sum
      intro n hn
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1 n hn) _)
    _ = (E.card:ℝ)/((2:ℝ)^j)^21 := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [← cancel_powers]
      exact div_le_div_of_nonneg_right (band_bound j h2) (by positivity)

/-- 任意正平移均被取最小值，包括起点和末端错位。 -/
theorem inverse_twenty_one : Summable (fun n : ℕ => 1 / (optimum n:ℝ)^21) := by
  apply summable_of_sum_le (c:=∑' j, band_price j) (by intro; dsimp; positivity)
  intro E
  let level := fun n => Nat.log 2 (optimum n)
  have cover : ∀ n ∈ E, level n ∈ E.image level := fun _ hn => mem_image_of_mem _ hn
  rw [← sum_fiberwise_of_maps_to cover]
  refine le_trans (sum_le_sum ?_) (band_summable.sum_le_tsum (E.image level) ?_)
  · intro j _
    exact one_band _ j (fun n hn => (mem_filter.mp hn).2)
  · intro j _
    have := uniformConstant_pos
    have hh := ratio_pos
    unfold band_price
    positivity

#print axioms optimum_spec
#print axioms inverse_twenty_one

end FreeShift
