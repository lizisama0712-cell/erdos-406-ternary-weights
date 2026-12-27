import LowWord
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Interval

/-! # 用长度为 h 的指数区间覆盖，并给每个小区间选择一个共同的截断位数 -/
namespace FreeShift
open Finset

theorem collect {E I : Finset ℕ} (parts : ℕ → Finset ℕ) (B : ℕ)
    (hc : ∀ n ∈ E, ∃ j ∈ I, n ∈ parts j)
    (hb : ∀ j ∈ I, (parts j).card ≤ B) :
    E.card ≤ I.card * B := by
  have hs : E ⊆ I.biUnion parts := fun n hn => mem_biUnion.mpr (hc n hn)
  calc
    E.card ≤ (I.biUnion parts).card := card_le_card hs
    _ ≤ ∑ j ∈ I, (parts j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ I, B := sum_le_sum hb
    _ = I.card * B := by simp

/-- 对同一截断块的有限轨道假设。后面的主文件用已有的计数定理消除此参数。 -/
def OrbitBound (K B : ℕ) : Prop :=
  ∀ (E : Finset ℕ) (x j : ℕ), 0 < j →
    (∀ n ∈ E, x ≤ n ∧ (low n j).card ≤ K ∧
      2^n % 3^j = (2^x % 3^j) * 2^(n-x)) → E.card ≤ B

theorem low_le {n j L : ℕ} (hj : j ≤ L) : (low n j).card ≤ (low n L).card := by
  apply card_le_card
  intro i hi
  simp only [low, mem_filter, mem_range] at hi ⊢
  exact ⟨hi.1.trans_le hj,hi.2⟩

private theorem slice_bound {E : Finset ℕ} {K L h B : ℕ} (ho : OrbitBound K B)
    (hb : 1 ≤ B) (hh : 0 < h) (hf : h = 1 ∨ (K+1)*h ≤ L)
    (dx : ∀ n ∈ E, ∀ x ∈ E, n < x+h)
    (sparse : ∀ n ∈ E, (low n L).card ≤ K) : E.card ≤ B := by
  by_cases hp : E.Nonempty
  · let x := E.min' hp
    have hx : x ∈ E := E.min'_mem hp
    have le (n : ℕ) (hn : n ∈ E) : x ≤ n := E.min'_le _ hn
    rcases hf with rfl | fit
    · have he : E ⊆ {x} := by
        intro n hn
        have h1 := le n hn
        have h2 := dx n hn x hx
        rw [mem_singleton]
        omega
      exact (card_le_card he).trans (by simpa using hb)
    obtain ⟨b,hb',gap⟩ := empty_block hh fit (sparse x hx)
    refine ho E x ((b+1)*h) (by positivity) ?_
    intro n hn
    have h := dx n hn x hx
    exact ⟨le n hn, (low_le hb').trans (sparse n hn),
       fixed_block (le n hn) (by omega) gap⟩
  · rw [not_nonempty_iff_eq_empty.mp hp]
    simp

def intervalCost (K B : ℕ) : ℕ := 1640*(K+1)*B

theorem local_count {E : Finset ℕ} {K L B : ℕ} (ho : OrbitBound K B)
    (hb : 1 ≤ B) (a : ℕ)
    (span : ∀ n ∈ E, a ≤ n ∧ n < a + 820*L)
    (sparse : ∀ n ∈ E, (low n L).card ≤ K) :
    E.card ≤ intervalCost K B := by
  let h := max 1 (L/(K+1))
  have hh : 0 < h := by dsimp [h]; omega
  have hf : h = 1 ∨ (K+1)*h ≤ L := by
    dsimp [h]
    by_cases h0 : L/(K+1) ≤ 1
    · exact Or.inl (max_eq_left h0)
    rw [max_eq_right (show 1 ≤ L/(K+1) by omega)]
    exact Or.inr (Nat.mul_div_le _ _)
  have hu : L ≤ 2*(K+1)*h := by
    have h1 : L/(K+1) < 2*h := by dsimp [h]; omega
    have h2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < K+1)).mp h1
    nlinarith
  let parts (i : ℕ) := E.filter (fun n => (n-a)/h = i)
  unfold intervalCost
  rw [← card_range (1640*(K+1))]
  apply collect parts
  · intro n hn
    refine ⟨(n-a)/h,mem_range.mpr ?_,mem_filter.mpr ⟨hn,rfl⟩⟩
    rw [Nat.div_lt_iff_lt_mul hh]
    have := span n hn
    have h0 : n-a < 820*L := by omega
    nlinarith
  · intro i _
    apply slice_bound ho hb hh hf
    · intro n hn x hx
      have e := (mem_filter.mp hn).2
      have f := (mem_filter.mp hx).2
      have h1 := Nat.mod_add_div (n-a) h
      have h2 := Nat.mod_add_div (x-a) h
      rw [e] at h1
      rw [f] at h2
      have h3 := Nat.mod_lt (n-a) hh
      have h4 := (span x (mem_filter.mp hx).1).1
      omega
    · exact fun n hn => sparse n (mem_filter.mp hn).1

#print axioms local_count

end FreeShift
