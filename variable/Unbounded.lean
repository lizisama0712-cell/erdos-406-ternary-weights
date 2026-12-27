import DyadicShift
import Ternary
import Mathlib.Tactic.NormNum

/-!
# 可随 n 任意选择的三进制平移
调用 J. Camarero Vera 的 Ternary.Signed 定理，不加入公理或有限表。
本文件给出正文中使用空白块的独立定量版本。
-/

namespace FreeShift
open Finset Ternary.Signed Ternary.Weighted

private theorem expansion (n j : ℕ) :
    ∃ (c : Fin (low n j).card → ℤ) (e : Fin (low n j).card → ℕ),
      (∀ i, (c i).natAbs ≤ 3^1) ∧
      (∑ i, c i * 3^(e i) : ℤ) = ((2^n % 3^j : ℕ):ℤ) := by
  let S := low n j
  let e : Fin S.card → ℕ := fun i => (S.equivFin.symm i).val
  refine ⟨fun i => (digit n (e i) : ℤ),e,?_,?_⟩
  · intro i
    simp only [Int.natAbs_natCast, pow_one]
    exact (Nat.mod_lt _ (by decide : 0 < 3)).le
  calc
    _ = ∑ i : S, (digit n i.val : ℤ) * 3^i.val :=
      Fintype.sum_equiv S.equivFin.symm _ _ (fun _ => rfl)
    _ = ∑ i ∈ S, (digit n i : ℤ) * 3^i :=
      sum_coe_sort S (fun i => (digit n i : ℤ) * 3^i)
    _ = _ := by exact_mod_cast low_sum n j

private theorem orbit_bound (K : ℕ) : OrbitBound K (41000*(K+1)^10) := by
  intro E x j hj h
  let u : ℝ := ((2^x % 3^j : ℕ):ℝ)/2^x
  have hu : u ≠ 0 := by
    have h0 := low_nonzero x j hj
    unfold u
    positivity
  have rep (n : ℕ) (hn : n ∈ E) : (n:ℤ) ∈ few u 1 (K+1) := by
    obtain ⟨hx,hk,he⟩ := h n hn
    obtain ⟨c,e,hc,eq⟩ := expansion n j
    have hp : 0 < (low n j).card := by
      have hz := low_nonzero n j hj
      by_contra! hh
      have hem : low n j = ∅ := card_eq_zero.mp (by omega)
      rw [← low_sum,hem,sum_empty] at hz
      omega
    refine ⟨(low n j).card,by omega,hp,1,c,e,by decide,by decide,hc,?_⟩
    rw [eq, he, zpow_natCast]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, one_mul]
    unfold u
    have exp : (2:ℝ)^n = 2^x*2^(n-x) := by rw [← pow_add,Nat.add_sub_of_le hx]
    rw [exp]
    field_simp
  have H := (Ternary.Changes.restricted hu (by decide : 0 < 1) (↑E : Set ℕ)
    (K := K+1) (fun n hn => rep n hn)).2.1
  simpa using H

theorem restricted_cover (K : ℕ) : covers K (100*(K+1)^10) := by
  intro E W hw h
  have rep (n : ℕ) (hn : n ∈ E) : (n:ℤ) ∈ few 1 W (K+1) := by
    obtain ⟨p,hp,hw',hk⟩ := h n hn
    exact ⟨distance p n,by omega,Ternary.Changes.varying hp hw' n⟩
  obtain ⟨F,_,hc,hf⟩ :=
    (Ternary.Changes.restricted (one_ne_zero : (1:ℝ) ≠ 0) hw (↑E : Set ℕ)
      (K := K+1) (fun n hn => rep n hn)).2.2
  exact ⟨F,hc,fun n hn => hf n hn⟩

/-- 划分步长区间所用的显式参数。 -/
noncomputable def levels (K : ℕ) : ℕ :=
  10 + 2 * start (2*(K+2))

theorem profile_size {K n p : ℕ} (hp : 0 < p) (hd : distance p n ≤ K) :
    n < 2^(levels K) := by
  let u := (3:ℝ)^p-1
  let E : Finset ℤ := {0,(n:ℤ)}
  have hu := Ternary.Changes.fixed_pos hp
  have r0 : Represents u 1 0 2 := by
    refine ⟨by decide,1,(fun i => if i.val = 0 then (1:ℤ) else -1),
      (fun i => if i.val = 0 then p else 0),by decide,by decide,?_,?_⟩
    · intro i
      dsimp only
      split <;> decide
    · rw [Fin.sum_univ_two]
      simp [u,sub_eq_add_neg]
  have rep (z : ℤ) (hz : z ∈ E) : ∃ k ≤ K+2, Represents u 1 z k := by
    simp [E] at hz
    rcases hz with rfl|rfl
    · exact ⟨2,by omega,r0⟩
    · exact ⟨distance p n,by omega,Ternary.Changes.fixed hp n⟩
  have ho : (↑E : Set ℤ) ⊆ orbit u 1 := by
    intro z hz
    obtain ⟨k,_,h⟩ := rep z hz
    exact ⟨k,h⟩
  obtain ⟨N,pos,_,growth,ub⟩ := profiles hu (by decide : 0 < 1) E ho
  have hbound (z : ℤ) (hz : z ∈ E) : N z 256 ≤ K+2 := by
    obtain ⟨k,hk,hf⟩ := rep z hz
    have hh := (least_spec (ho hz)).2 k hf
    have he := ub z hz
    norm_num at he
    exact he.trans (hh.trans hk)
  by_cases hn : n < 410
  · have hb : 2^10 ≤ (2:ℕ)^(levels K) := Nat.pow_le_pow_right (by decide) (by unfold levels; omega)
    omega
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ n/(8/5*256) by
      rw [le_div_iff₀ (by norm_num)]
      have : (410:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
      linarith) (show (1:ℝ) < 5/2 by norm_num)
  have lo : width 256 j ≤ (n:ℝ) := by
    rw [width, mul_comm]
    exact (le_div_iff₀ (by norm_num)).mp hj
  have hi : (n:ℝ) < width 256 (j+1) := by
    rw [width, mul_comm]
    exact (div_lt_iff₀ (by norm_num)).mp hj'
  have restr (z : ℤ) (hz : z ∈ E) (hs : Success 1 256 256 j (N z)) :
      tier j < 2*(K+2) := by
    by_contra! ht
    have h := hs (tier j + 2) (by omega) (by rw [limit,ite_eq_right (by omega)])
    rw [factor, ite_eq_right (by omega)] at h
    have h1 : (1:ℝ) ≤ N z (radius 1 256 256 j (tier j+2)) := by
      exact_mod_cast pos z hz _
    have h2 : (N z 256:ℝ) ≤ (K:ℝ)+2 := by exact_mod_cast hbound z hz
    have h3 : 2*((K:ℝ)+2) ≤ tier j := by exact_mod_cast ht
    push_cast at h
    nlinarith
  have h0 : (0:ℤ) ∈ E := by simp [E]
  have h1 : (n:ℤ) ∈ E := by simp [E]
  have gr := growth 256 (by norm_num) j 256 le_rfl
    (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5/2)))
    (by norm_num) 0 h0 n h1 (by omega) (by simpa using lo) (by simpa using hi)
  have ht : tier j < 2*(K+2) := gr.elim (restr 0 h0) (restr n h1)
  have hle : j+1 ≤ start (2*(K+2)) := by
    have ht' : tier j+1 ≤ 2*(K+2) := ht
    refine (tier_range j).2.trans_le ?_
    simp only [start,ite_eq_right (show tier j+1 ≠ 0 by omega),
      ite_eq_right (show 2*(K+2) ≠ 0 by omega)]
    exact Nat.add_le_add_left (Nat.mul_le_mul ht'
      (Nat.add_le_add_left (Nat.clog_mono_right 2 ht') _)) _
  have hb : (n:ℝ) < (2:ℝ)^(levels K) := by
    rw [levels,pow_add,pow_mul]
    refine hi.trans_le ?_
    unfold width
    exact mul_le_mul (by norm_num) ((pow_le_pow_left₀ (by norm_num)
      (by norm_num : (5/2:ℝ) ≤ 2^2) _).trans (pow_le_pow_right₀ (by norm_num) hle))
      (by positivity) (by positivity)
  exact_mod_cast hb

/-- 普通三进制，所有正整数步长的并集。有限性和显式多项式对数界。 -/
theorem variable_shift (K : ℕ) :
    {n | admissible K n}.Finite ∧
    {n | admissible K n}.ncard ≤
      (levels K+1) * (6724000000*(K+1)^21) := by
  have he (n : ℕ) (hn : admissible K n) : n < 2^(levels K) := by
    obtain ⟨p,hp,h⟩ := hn
    exact profile_size hp h
  have hb := global_count (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 100*(K+1)^10)
    (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 41000*(K+1)^10) (orbit_bound K) (restricted_cover K) he
  convert hb using 2
  unfold intervalCost
  ring

#print axioms variable_shift

end FreeShift
