import CroppedSigned
import Ternary.Signed.Main

/-! # 以同一整数为因子的两个稀疏值的距离上界 -/
namespace Sparse406
open Finset Ternary.Signed Ternary.Weighted

variable {W H K n d x y : ℕ} {z : ℤ}

noncomputable def bands (d K : ℕ) := 2*start (2*(2^d*K))

theorem pair_distance (hw : 0 < W) (hh : 0 < H) (hz : z ≠ 0)
    (ha : Short W H z) (hb : Short W H (z*2^n)) :
    n < 410*(2^(2*start (2*H))*W) := by
  let s := 256*(W:ℝ)
  have hw1 : (1:ℝ) ≤ W := by exact_mod_cast hw
  have hs : 0 < s := by unfold s; positivity
  by_cases hn : n < 410*W
  · exact hn.trans_le (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (by positivity)))
  let E : Finset ℤ := {0,(n:ℤ)}
  have rep (t : ℤ) (ht : t ∈ E) : ∃ k ≤ H, Represents (z:ℝ) W t k := by
    simp [E] at ht
    rcases ht with rfl|rfl
    · simpa using (Short.represents (n:=0) hz (W:=W) (K:=H) (by simpa using ha))
    · exact hb.represents hz
  have ho : (↑E : Set ℤ) ⊆ orbit z W := by
    intro t ht
    obtain ⟨k,_,h⟩ := rep t ht
    exact ⟨k,h⟩
  obtain ⟨N,pos,_,growth,ub⟩ := profiles (by exact_mod_cast hz : (z:ℝ) ≠ 0) hw E ho
  have hbound (t : ℤ) (ht : t ∈ E) : N t s ≤ H := by
    obtain ⟨k,hk,hf⟩ := rep t ht
    exact (ub t ht).trans (((least_spec (ho ht)).2 k hf).trans hk)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ n/(8/5*s) by
      rw [le_div_iff₀ (by positivity)]
      have : 410*(W:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
      unfold s; linarith) (show (1:ℝ) < 5/2 by norm_num)
  have lo : width s j ≤ (n:ℝ) := by
    rw [width, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hj
  have hi : (n:ℝ) < width s (j+1) := by
    rw [width, mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hj'
  have restr (t : ℤ) (ht : t ∈ E) (hsu : Success W s s j (N t)) :
      tier j < 2*H := by
    by_contra! htier
    have h := hsu (tier j + 2) (by omega) (by rw [limit,ite_eq_right (by omega)])
    rw [factor, ite_eq_right (by omega)] at h
    have h1 : (1:ℝ) ≤ N t (radius W s s j (tier j+2)) := by
      exact_mod_cast pos t ht _
    have h2 : (N t s:ℝ) ≤ H := by exact_mod_cast hbound t ht
    have h3 : 2*(H:ℝ) ≤ tier j := by exact_mod_cast htier
    push_cast at h
    nlinarith
  have h0 : (0:ℤ) ∈ E := by simp [E]
  have h1 : (n:ℤ) ∈ E := by simp [E]
  have gr := growth s le_rfl j s le_rfl
    (le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5/2)))
    (by linarith) 0 h0 n h1 (by omega) (by simpa using lo) (by simpa using hi)
  have ht : tier j < 2*H := gr.elim (restr 0 h0) (restr n h1)
  have hle : j+1 ≤ start (2*H) := by
    have ht' : tier j+1 ≤ 2*H := ht
    refine (tier_range j).2.trans_le ?_
    simp only [start,ite_eq_right (show tier j+1 ≠ 0 by omega),
      ite_eq_right (show 2*H ≠ 0 by omega)]
    exact Nat.add_le_add_left (Nat.mul_le_mul ht'
      (Nat.add_le_add_left (Nat.clog_mono_right 2 ht') _)) _
  have hend : (n:ℝ) < 410*(2^(2*start (2*H))*(W:ℝ)) := by
    refine hi.trans_le ?_
    unfold width
    rw [pow_mul,show (410:ℝ)*(((2:ℝ)^2)^start (2*H)*(W:ℝ)) = 410*W*((2:ℝ)^2)^start (2*H) by ring]
    exact mul_le_mul (by unfold s; linarith) ((pow_le_pow_left₀ (by norm_num)
      (by norm_num : (5/2:ℝ) ≤ 2^2) _).trans (pow_le_pow_right₀ (by norm_num) hle))
      (by positivity) (by positivity)
  exact_mod_cast hend

def Hit (d W K : ℕ) (z : ℤ) (n : ℕ) : Prop :=
  ∃ B, Allowed d W B ∧ Short 0 K (B*z*2^n)

theorem Hit.weaken {V : ℕ} (h : Hit d W K z n) (hw : W ≤ V) : Hit d V K z n := by
  obtain ⟨B,hB,hs⟩ := h
  exact ⟨B,hB.weaken hw,hs⟩

theorem Hit.distance (hw : 0 < W) (hk : 1 ≤ K) (hz : ¬3 ∣ z)
    (hx : Hit d W K z x) (hy : Hit d W K z y) (hlt : x ≤ y) :
    y-x < 410*(2^(bands d K)*W) := by
  obtain ⟨A,hA,he⟩ := hx
  obtain ⟨B,hB,hf⟩ := hy
  let m := B*(A*z*2^x)
  have hm : m ≠ 0 := by
    have hn : ¬3 ∣ m := unit_mul hB.1 (unit_mul (unit_mul hA.1 hz) (unit_pow x))
    exact fun e => hn (e ▸ dvd_zero _)
  have ht : m*2^(y-x) = A*(B*z*2^y) := by
    unfold m
    rw [show (2:ℤ)^y = 2^x * 2^(y-x) by rw [← pow_add,Nat.add_sub_of_le hlt]]
    ring
  exact pair_distance hw (by positivity) hm (hB.spread he) (ht.symm ▸ hA.spread hf)

#print axioms Hit.distance

end Sparse406
