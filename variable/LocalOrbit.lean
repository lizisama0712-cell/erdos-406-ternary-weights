import Cropped
import LowWord
import Ternary.Long

/-! # 直接在完整的普通三进制字上使用移动的截断边界 -/
namespace FreeShift
open Finset Ternary Ternary.Scale Ternary.Word Ternary.Weighted

def support (n : ℕ) := low n (n+1)

theorem support_good (n : ℕ) : Good (support n) (digit n) := by
  intro i hi
  have h := (mem_filter.mp hi).2
  exact ⟨Nat.pos_of_ne_zero h, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 3))⟩

theorem support_eval (n : ℕ) : Word.val (support n) (digit n) = 2^n := by
  unfold Word.val support
  rw [low_sum, Nat.mod_eq_of_lt]
  have h0 : (2:ℕ)^n ≤ 3^n := Nat.pow_le_pow_left (by decide) _
  rw [pow_succ]
  have h1 : 0 < (3:ℕ)^n := by positivity
  omega

theorem support_bottom (n : ℕ) : 0 ∈ support n := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),?_⟩
  simpa [digit] using (low_nonzero n 1 (by decide)).ne'

noncomputable def resolution (L n : ℕ) := cropped L (support n)

theorem resolution_growth (L : ℕ) (E : Finset ℕ) :
    PairGrowth E 1 (resolution L) := by
  intro s hs j a ha hua hub x _ y _ hxy hv hv'
  have he : Word.val (support y) (digit y) = 2^(y-x)*Word.val (support x) (digit x) := by
    rw [support_eval,support_eval,← pow_add,Nat.sub_add_cancel hxy.le]
  exact cropped_endpoint L Ternary.Scale.long (support_good x) (support_good y) he
    (by simpa using hs) ha hua hub hv hv'

theorem resolution_bound (L n : ℕ) (s : ℝ) : resolution L n s ≤ (low n L).card := by
  unfold resolution cropped
  refine (packing_le_card (crop L ⌊s⌋₊ (support n)) ⌊s⌋₊).trans (card_le_card ?_)
  intro i hi
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp h1).2⟩

theorem resolution_pos (L n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hl : s < L) :
    0 < resolution L n s := cropped_pos (support_bottom n) hs hl

#print axioms resolution_growth
#print axioms resolution_bound

end FreeShift
