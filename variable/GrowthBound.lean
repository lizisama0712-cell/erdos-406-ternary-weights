import Progressions

/-! # 从分层递推得到显式计数上界 -/
namespace Sparse406
open Finset FreeShift Ternary.Weighted

variable {i d K J h : ℕ} {z : ℤ}

theorem bands_le (hk : 1 ≤ K) (hj : K ≤ 2^J) (hi : i ≤ d) :
    bands i K + 3 ≤ 4*(2^d*K)*(40+d+J) := by
  have h1 : 1 ≤ 2^d*K := by simpa using Nat.mul_le_mul (Nat.one_le_pow d 2 (by decide)) hk
  have h2 : 2^i*K ≤ 2^d*K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
  have h3 : Nat.clog 2 (2*(2^i*K)) ≤ 1+d+J := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_add,pow_one,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) hj)
  have hp : 2*(2^i*K) ≠ 0 := by positivity
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) (Nat.add_le_add_left h3 35)
  rw [bands,start,ite_eq_right hp]
  nlinarith

theorem allowance_pos (hk : 1 ≤ K) (i : ℕ) : 1 ≤ allowance i K := by
  induction i with
  | zero => exact price_pos hk
  | succ i ih =>
    rw [allowance]
    omega

theorem allowance_bound (hk : 1 ≤ K) (hj : K ≤ 2^J) (hi : i ≤ d) :
    allowance i K ≤ price K * (4*(2^d*K)*(40+d+J)*longPrice K)^i := by
  induction i with
  | zero => simp [allowance]
  | succ i ih =>
    have h1 := allowance_pos hk i
    have h2 : 1 ≤ longPrice K := by unfold longPrice; have := price_pos hk; omega
    calc
      _ ≤ allowance i K * ((bands (i+1) K+3)*longPrice K) := by
        rw [allowance]
        have hp := Nat.mul_le_mul_left (allowance i K) h2
        have hq := Nat.mul_le_mul_right (longPrice K) h1
        nlinarith
      _ ≤ (price K * (4*(2^d*K)*(40+d+J)*longPrice K)^i) *
          (4*(2^d*K)*(40+d+J)*longPrice K) :=
        Nat.mul_le_mul (ih (by omega)) (Nat.mul_le_mul_right _ (bands_le hk hj hi))
      _ = _ := by rw [pow_succ,mul_assoc]

noncomputable def major (d K J : ℕ) : ℝ :=
  820000*(K:ℝ)^alpha *
    (10076160000 * (2:ℝ)^d * ((40:ℝ)+d+J) * K * (K:ℝ)^alpha)^d

theorem real_allowance (hk : 1 ≤ K) (hj : K ≤ 2^J) (d : ℕ) :
    (410:ℝ)*allowance d K ≤ major d K J := by
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (allowance_bound hk hj (le_refl d))
  unfold longPrice at ha
  push_cast at ha
  have hp : (price K:ℝ) ≤ 2000*(K:ℝ)^alpha := Nat.floor_le (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left ha (by norm_num)) ?_
  calc
    _ ≤ 410*(2000*(K:ℝ)^alpha *
        (4*(2^d*K)*(40+d+J)*(1230*1024*(2000*(K:ℝ)^alpha)))^d) := by
      gcongr
      norm_num
    _ = _ := by unfold major; ring

theorem explicit_count (hz : z ≠ 0) (hk : 1 ≤ K) (hj : K ≤ 2^J) (d : ℕ) :
    {n | Hit d 0 K z n}.Finite ∧ ({n | Hit d 0 K z n}.ncard:ℝ) ≤ major d K J := by
  obtain ⟨hf,hc⟩ := uniform_count hz hk d
  exact ⟨hf,le_trans (by exact_mod_cast hc) (real_allowance hk hj d)⟩

#print axioms explicit_count

theorem price_tenth (hk : 1 ≤ K) : price K ≤ 2000*K^10 := by
  have he : alpha ≤ (↑(10:ℕ):ℝ) := by norm_num [alpha]
  have hp := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk : (1:ℝ) ≤ K) he
  rw [Real.rpow_natCast] at hp
  have hh : (price K:ℝ) ≤ 2000*(K:ℝ)^alpha := Nat.floor_le (by positivity)
  exact_mod_cast hh.trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2000))

theorem integer_price (hh : 1 ≤ h) :
    410*allowance h (h*2^h) ≤
      2^(12*h^2+50*h+20)*h^(12*h+10) := by
  let K := h*2^h
  have hk : 1 ≤ K := by simpa [K] using Nat.mul_le_mul hh (Nat.one_le_pow h 2 (by decide))
  have hj : K ≤ 2^(2*h) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hl := allowance_bound hk hj (le_refl h)
  have hp := price_tenth hk
  have hm : 40+h+2*h ≤ 64*h := by omega
  have hx : 4*(2^h*K)*(40+h+2*h)*longPrice K ≤ 2^40*2^h*h*K^11 := by
    unfold longPrice
    calc
      _ ≤ 4*(2^h*K)*(64*h)*(1230*1024*(2000*K^10)) := by gcongr
      _ = (4*64*1230*1024*2000)*(2^h*h*K^11) := by ring
      _ ≤ (2:ℕ)^40*(2^h*h*K^11) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  have ha : 410*price K ≤ 2^20*K^10 :=
    (Nat.mul_le_mul_left 410 hp).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))
  calc
    _ ≤ 410*(price K * (4*(2^h*K)*(40+h+2*h)*longPrice K)^h) := Nat.mul_le_mul_left _ hl
    _ ≤ (2^20*K^10)*(2^40*2^h*h*K^11)^h := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul ha (Nat.pow_le_pow_left hx _)
    _ = _ := by
      unfold K
      simp only [mul_pow, ← pow_mul]
      ring

theorem progression_count (hh : 1 ≤ h) :
    {n : ℕ | FewLines h (2^n)}.Finite ∧
    {n : ℕ | FewLines h (2^n)}.ncard ≤ 2^(12*h^2+50*h+20)*h^(12*h+10) := by
  obtain ⟨hf,hc⟩ := unrelated_steps hh
  exact ⟨hf,hc.trans (integer_price hh)⟩

#print axioms progression_count

end Sparse406
