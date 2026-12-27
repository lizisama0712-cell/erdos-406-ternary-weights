import Descent

/-! # 消去公共因子中的 3 幂，不要求短表示的幂次互不相同 -/
namespace Sparse406
open Finset

variable {K W d n i : ℕ} {x z : ℤ}

theorem short_sum {ι : Type} (S : Finset ι) (c : ι → ℤ) (e : ι → ℕ)
    (hc : ∀ i ∈ S, (c i).natAbs ≤ 1) : Short 0 S.card (∑ i ∈ S, c i * 3^(e i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Short.zero _ _
  | @insert j S hj ih =>
    have h1 := hc j (mem_insert_self _ _)
    have h2 := ih (fun i hi => hc i (mem_insert_of_mem hi))
    rw [sum_insert hj,card_insert_of_notMem hj,add_comm S.card]
    exact (Short.one (by simpa using h1 : (c j).natAbs ≤ 3^0) (e j)).add h2

theorem small_int (h : x.natAbs ≤ K) : Short 0 K x := by
  let u : ℤ := if 0 ≤ x then 1 else -1
  have hu : u.natAbs ≤ 1 := by unfold u; split <;> decide
  have h1 := short_sum (range x.natAbs) (fun _ => u) (fun _ => 0) (fun _ _ => hu)
  simp only [pow_zero,mul_one,sum_const,card_range,nsmul_eq_mul] at h1
  have he : (x.natAbs:ℤ)*u = x := by
    unfold u
    split <;> simp only [mul_neg,mul_one] <;> omega
  rw [he] at h1
  exact h1.mono h

theorem Short.div_three (h : Short 0 K (3*x)) : Short 0 K x := by
  obtain ⟨k,hk,c,e,hc,he⟩ := h
  let J := univ.filter (fun i => e i = 0)
  let T := univ.filter (fun i => ¬e i = 0)
  let H := ∑ i ∈ J, c i
  let U := ∑ i ∈ T, c i*3^(e i-1)
  have heq : H + 3*U = 3*x := by
    rw [← he, ← sum_filter_add_sum_filter_not univ (fun i => e i = 0)]
    unfold H U
    rw [mul_sum]
    congr 1
    · exact sum_congr rfl (fun i hi => by simp [(mem_filter.mp hi).2])
    · apply sum_congr rfl
      intro i hi
      have hpos : e i ≠ 0 := (mem_filter.mp hi).2
      rw [mul_left_comm,← pow_succ', Nat.sub_add_cancel (by omega)]
  have hh : H.natAbs ≤ J.card := by
    refine le_trans (Int.natAbs_sum_le J c) ?_
    simpa using (sum_le_sum (s:=J) (fun i _ => hc i))
  have hs : Short 0 J.card (x-U) := small_int (by omega)
  have ht : Short 0 T.card U := short_sum T c (fun i => e i-1) (fun i _ => by simpa using hc i)
  have htot : J.card+T.card ≤ K := by
    simpa [J,T] using (card_filter_add_card_filter_not (s:=(univ : Finset (Fin k)))
      (fun i => e i = 0)).trans_le (by simpa using hk : (univ : Finset (Fin k)).card ≤ K)
  simpa using (hs.add ht).mono htot

theorem Short.div_pow (h : Short 0 K (3^i*x)) : Short 0 K x := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih h.div_three

theorem unit_part (hz : z ≠ 0) : ∃ (u : ℤ) (i : ℕ), ¬3 ∣ u ∧ z = 3^i*u := by
  obtain ⟨c,i,_,hu,he⟩ :=
    Ternary.Signed.unit_decomposition z.natAbs (Int.natAbs_pos.mpr hz)
  have hc : ¬ (3:ℤ) ∣ c := by exact_mod_cast hu
  have ha : (3:ℤ)^i*c = z.natAbs := by
    rw [mul_comm]
    exact_mod_cast he
  by_cases h : 0 ≤ z
  · exact ⟨c,i,hc,by omega⟩
  · exact ⟨-(c:ℤ),i,by simpa,by rw [mul_neg]; omega⟩

theorem Hit.strip {u : ℤ} (he : z = 3^i*u)
    (h : Hit d W K z n) : Hit d W K u n := by
  obtain ⟨B,hB,hs⟩ := h
  refine ⟨B,hB,Short.div_pow (i:=i) ?_⟩
  rw [he,show B*(3^i*u)*2^n = 3^i*(B*u*2^n) by ring] at hs
  exact hs

theorem uniform_count (hz : z ≠ 0) (hk : 1 ≤ K) (d : ℕ) :
    {n | Hit d 0 K z n}.Finite ∧ {n | Hit d 0 K z n}.ncard ≤ 410*allowance d K := by
  obtain ⟨u,i,hu,he⟩ := unit_part hz
  have inc : {n | Hit d 0 K z n} ⊆ {n | Hit d 1 K u n} := by
    intro n hn
    exact (Hit.strip he hn).weaken (by decide)
  obtain ⟨hf,hc⟩ := cube_count (by decide : 0 < 1) hk hu d
  exact ⟨hf.subset inc, (Set.ncard_le_ncard inc hf).trans hc⟩

#print axioms uniform_count

end Sparse406
