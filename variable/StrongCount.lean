import LocalCount
import Unbounded

/-! # 合并无上界步长的分解与局部实数幂计数 -/
namespace FreeShift
open Finset Ternary.Weighted

theorem stronger (K : ℕ) :
    {n | admissible K n}.Finite ∧
    {n | admissible K n}.ncard ≤ (levels K+1) * (100*(K+1)^10*localPrice K) := by
  have ha : 1 ≤ 100*(K+1)^10 := Nat.succ_le_of_lt (by positivity)
  refine global_by_interval ha (fun a => low_interval a) (restricted_cover K) ?_
  intro n hn
  obtain ⟨p,hp,hd⟩ := hn
  exact profile_size hp hd

theorem real_estimate {K : ℕ} {E : Finset ℕ}
    (h : ∀ n ∈ E, admissible K n) :
    (E.card:ℝ) ≤ ((levels K:ℝ)+1)*(100*((K:ℝ)+1)^10*(688537600000*((K:ℝ)+1)^alpha)) := by
  have hs : (↑E : Set ℕ) ⊆ {n | admissible K n} := fun n hn => h n hn
  have ha := (Set.ncard_le_ncard hs (stronger K).1).trans (stronger K).2
  rw [Set.ncard_coe_finset] at ha
  have hb := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hb
  refine hb.trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (price_bound K) (by positivity)) (by positivity)

theorem level_bound (j : ℕ) :
    levels (2^(j+1)) + 1 ≤ 32*2^j*(j+40) := by
  let K := 2^(j+1)
  have he : K = 2^j*2 := by unfold K; rw [pow_succ]
  have hp : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hw : 2*(K+2) ≤ 8*2^j := by omega
  have hlog : Nat.clog 2 (2*(K+2)) ≤ j+3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,mul_comm (2^j:ℕ) (2^3:ℕ)]
    exact hw
  have hmul := Nat.mul_le_mul hw (Nat.add_le_add_left hlog 35)
  change levels K + 1 ≤ _
  rw [levels,start,ite_eq_right (show 2*(K+2) ≠ 0 by omega)]
  nlinarith [Nat.zero_le (j*2^j)]

noncomputable def uniformConstant : ℝ :=
  32*(100*3^10*(688537600000*(3:ℝ)^alpha))

theorem uniformConstant_pos : 0 < uniformConstant := by
  unfold uniformConstant
  positivity

theorem band_bound {E : Finset ℕ} (j : ℕ)
    (h : ∀ n ∈ E, admissible (2^(j+1)) n) :
    (E.card:ℝ) ≤ uniformConstant * ((j:ℝ)+40) * ((2:ℝ)^j)^11 * ((2:ℝ)^j)^alpha := by
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (level_bound j)
  push_cast at hl
  have hk : (2:ℝ)^(j+1)+1 ≤ 3*2^j := by
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=j)]
  have hh := real_estimate h
  push_cast at hh
  apply hh.trans
  calc
    _ ≤ (32*2^j*((j:ℝ)+40))*(100*(3*2^j:ℝ)^10*(688537600000*(3*2^j:ℝ)^alpha)) := by
      refine mul_le_mul hl ?_ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk _)
        (by norm_num)) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hk alpha_pos.le) (by norm_num))
            (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity : (0:ℝ) ≤ 2^j)]
      unfold uniformConstant
      ring

#print axioms stronger
#print axioms band_bound

end FreeShift
