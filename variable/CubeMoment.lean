import GrowthBound
import Converges

/-! # 无次数限制的多重一次乘数族的统一逆矩 -/
namespace Sparse406
open Finset FreeShift

variable {d K M n : ℕ} {z : ℤ} {E : Finset ℕ}

noncomputable def baseConst (d : ℕ) : ℝ :=
  820000*(2:ℝ)^alpha*(10076160000*(2:ℝ)^d*(41+d)*2*(2:ℝ)^alpha)^d

theorem base_pos (d : ℕ) : 0 < baseConst d := by
  unfold baseConst
  positivity

theorem band_price_bound (j d : ℕ) :
    major d (2^(j+1)) (j+1) ≤
      baseConst d*((j:ℝ)+1)^d*((2:ℝ)^j)^(11*d)*((2:ℝ)^alpha)^j := by
  have h1 : 40+(d:ℝ)+(j+1) ≤ (41+d)*((j:ℝ)+1) := by nlinarith
  have h2 : ((2:ℝ)^j)^alpha = ((2:ℝ)^alpha)^j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (j:ℝ) alpha,
      Real.rpow_mul_natCast (by norm_num)]
  have h3 : ((2:ℝ)^alpha)^j ≤ ((2:ℝ)^j)^10 := by
    rw [← h2, ← Real.rpow_natCast ((2:ℝ)^j) 10]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)) (by norm_num [alpha])
  unfold major
  push_cast
  rw [pow_succ (2:ℝ) j,Real.mul_rpow (by positivity) (by norm_num),h2]
  calc
    _ ≤ 820000*(((2:ℝ)^alpha)^j*2^alpha) *
         (10076160000*2^d*((41+d)*((j:ℝ)+1))*(2^j*2)*(((2:ℝ)^j)^10*2^alpha))^d := by
      gcongr
    _ = _ := by
      unfold baseConst
      rw [pow_mul _ 11 d]
      simp only [mul_pow]
      ring

noncomputable def cost (d j : ℕ) := baseConst d*((j:ℝ)+1)^d*ratio^j

theorem cost_nonneg (d j : ℕ) : 0 ≤ cost d j := by
  have := base_pos d
  have h := ratio_pos
  unfold cost
  positivity

theorem cost_summable (d : ℕ) : Summable (cost d) := by
  have h0 := ratio_pos
  have h1 := summable_pow_mul_geometric_of_norm_lt_one d
    (show ‖ratio‖ < 1 by rw [Real.norm_of_nonneg h0.le]; exact ratio_lt)
  have h2 := (summable_nat_add_iff 1).2 h1
  convert h2.mul_left (baseConst d / ratio) using 1
  ext j
  unfold cost
  rw [pow_succ]
  push_cast
  field_simp

theorem Hit.mono (h : Hit d 0 K z n) (hk : K ≤ M) : Hit d 0 M z n := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,h.mono hk⟩

theorem band_card (hz : z ≠ 0) (j : ℕ) (h : ∀ n ∈ E, Hit d 0 (2^(j+1)) z n) :
    (E.card:ℝ) ≤ baseConst d*((j:ℝ)+1)^d*((2:ℝ)^j)^(11*d)*((2:ℝ)^alpha)^j := by
  obtain ⟨hf,hc⟩ := explicit_count hz (Nat.one_le_pow (j+1) 2 (by decide)) (le_refl _) d
  have ha := Set.ncard_le_ncard (show (↑E : Set ℕ) ⊆ {n | Hit d 0 (2^(j+1)) z n}
    from fun n hn => h n hn) hf
  rw [Set.ncard_coe_finset] at ha
  exact (Nat.cast_le.mpr ha).trans (hc.trans (band_price_bound j d))

private theorem cancel (d j : ℕ) :
    baseConst d*((j:ℝ)+1)^d*((2:ℝ)^j)^(11*d)*((2:ℝ)^alpha)^j /
    ((2:ℝ)^j)^(10+11*d) = cost d j := by
  have hx : ((2:ℝ)^10)^j = ((2:ℝ)^j)^10 := by
    rw [← pow_mul,← pow_mul, mul_comm 10 j]
  rw [pow_add _ 10,cost,ratio,div_pow,hx]
  field_simp

theorem payment {v : ℕ → ℕ} (hz : z ≠ 0) (hv : ∀ n, 0 < v n)
    (hc : ∀ n, Hit d 0 (v n) z n) (j : ℕ)
    (he : ∀ n ∈ E, Nat.log 2 (v n) = j) :
    ∑ n ∈ E, 1/(v n:ℝ)^(10+11*d) ≤ cost d j := by
  have h1 (n) (hn : n ∈ E) : 2^j ≤ v n := by
    rw [← he n hn]
    exact Nat.pow_log_le_self 2 (hv n).ne'
  have h2 (n) (hn : n ∈ E) : Hit d 0 (2^(j+1)) z n := by
    apply (hc n).mono
    rw [← he n hn]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  calc
    _ ≤ ∑ _n ∈ E, 1 / ((2:ℝ)^j)^(10+11*d) := by
      apply sum_le_sum
      intro n hn
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1 n hn) _)
    _ = (E.card:ℝ)/((2:ℝ)^j)^(10+11*d) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [← cancel]
      exact div_le_div_of_nonneg_right (band_card hz j h2) (by positivity)

theorem uniform_moment (d : ℕ) :
    ∃ C : ℝ, ∀ (z : ℤ), z ≠ 0 → ∀ v : ℕ → ℕ, (∀ n, 0 < v n) →
      (∀ n, Hit d 0 (v n) z n) →
      Summable (fun n : ℕ => 1/(v n:ℝ)^(10+11*d)) ∧
      (∑' n : ℕ, 1/(v n:ℝ)^(10+11*d)) ≤ C := by
  refine ⟨∑' j, cost d j,?_⟩
  intro z hz v hv hc
  have bound (E : Finset ℕ) :
      ∑ n ∈ E, 1/(v n:ℝ)^(10+11*d) ≤ ∑' j, cost d j := by
    let level := fun n => Nat.log 2 (v n)
    have cover : ∀ n ∈ E, level n ∈ E.image level := fun _ hn => mem_image_of_mem _ hn
    rw [← sum_fiberwise_of_maps_to cover]
    refine le_trans (sum_le_sum ?_) ((cost_summable d).sum_le_tsum (E.image level)
      (fun j _ => cost_nonneg d j))
    intro j _
    exact payment hz hv hc j (fun n hn => (mem_filter.mp hn).2)
  have hs := summable_of_sum_le (by intro n; dsimp; positivity) bound
  exact ⟨hs,le_of_tendsto hs.hasSum (Filter.Eventually.of_forall bound)⟩

#print axioms uniform_moment

end Sparse406
