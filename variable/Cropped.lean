import Ternary.Scales

/-!
# 在有限低位窗口内比较两个完整字的局部稀疏程度
Adapted from Ternary.Growth and Ternary.Scales, © 2026 Jorge Camarero Vera.
See NOTICE.md for the MIT license. The varying right boundary is added here.
-/

namespace FreeShift
open Finset Ternary Ternary.Scale Ternary.Word Ternary.Weighted

def crop (L a : ℕ) (P : Finset ℕ) : Finset ℕ := P.filter (fun i => i+a < L)

noncomputable def cropped (L : ℕ) (P : Finset ℕ) (u : ℝ) :=
  packing (crop L ⌊u⌋₊ P) ⌊u⌋₊

theorem cropped_anti (L : ℕ) (P : Finset ℕ) : Antitone (cropped L P) := by
  intro a b hab
  have hd := Nat.floor_mono hab
  refine le_trans (packing_mono (S := crop L ⌊b⌋₊ P) (T := crop L ⌊a⌋₊ P) ?_ _)
    (packing_antitone _ hd)
  intro i hi
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h,by omega⟩

theorem cropped_pos {L : ℕ} {P : Finset ℕ} {u : ℝ} (h0 : 0 ∈ P) (hu : 0 ≤ u)
    (hl : u < L) : 0 < cropped L P u := by
  have h : ⌊u⌋₊ < L := by exact_mod_cast (Nat.floor_le hu).trans_lt hl
  exact packing_pos ⟨0,mem_filter.mpr ⟨h0,by omega⟩⟩ _

variable {P Q : Finset ℕ} {a t h m c : ℕ}

theorem crop_compare (L : ℕ) (hready : Ready P Q a h t)
    (hm : 2 ≤ m) (ht : m ≤ limit t)
    (hc : m*(a+h)+(m-1)*(a+h)+a ≤ c) :
    factor t m * (packing (crop L c (P ∪ Q)) c : ℝ) ≤ (max (packing (crop L a P) a) (packing (crop L a Q) a) : ℕ) := by
  obtain ⟨C,hs,hd,ec⟩ := packing_attained (crop L c (P ∪ Q)) c
  let l := m*(a+h)
  let r := (m-1)*(a+h)
  let p := fun z => packing (near P z l r) a
  let q := fun z => packing (near Q z l r) a
  let M := max (packing (crop L a P) a) (packing (crop L a Q) a)
  have hd' : Separated (l+r+a) C := by
    intro x hx y hy hxy
    exact lt_of_le_of_lt (Nat.add_le_add_left hc _) (hd x hx y hy hxy)
  have near_bound (S : Finset ℕ) :
      (∑ z ∈ C, packing (near S z l r) a) ≤ packing (crop L a S) a := by
    refine le_trans (sum_le_sum ?_) (sum_near_le hd' (crop L a S))
    intro z hz
    have h1 := (mem_filter.mp (hs hz)).2
    have h2 : l+r+a ≤ c := hc
    apply packing_mono
    intro i hi
    obtain ⟨h3,h4,h5⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3,by omega⟩,h4,h5⟩
  have hp : (∑ z ∈ C, p z) ≤ M := le_trans (near_bound P) (le_max_left _ _)
  have hq : (∑ z ∈ C, q z) ≤ M := le_trans (near_bound Q) (le_max_right _ _)
  rw [ec,factor]
  change _ ≤ (M:ℝ)
  split_ifs with hzero
  · have lo : C.card * (2*m-1) ≤ m*M := by
      calc
        _ = ∑ _z ∈ C, (2*m-1) := by simp
        _ ≤ ∑ z ∈ C, (p z+(m-1)*q z) := by
          apply sum_le_sum
          intro z hz
          obtain ⟨hz0,hz1⟩ := alternatives hready (mem_filter.mp (hs hz)).1 hm rfl rfl
          exact short_inequality hm hz0 hz1
        _ = (∑ z ∈ C, p z) + (m-1)*(∑ z ∈ C, q z) := by rw [sum_add_distrib,mul_sum]
        _ ≤ M+(m-1)*M := Nat.add_le_add hp (Nat.mul_le_mul_left _ hq)
        _ = _ := by rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have cast : (C.card:ℝ) * (2*(m:ℝ)-1) ≤ m*(M:ℝ) := by
      have hx := (Nat.cast_le (α := ℝ)).mpr lo
      rw [Nat.cast_mul,Nat.cast_sub (by omega)] at hx
      push_cast at hx
      exact hx
    have hpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    field_simp
    linarith
  · rw [limit,ite_eq_right hzero] at ht
    have lo : C.card * (m+1) ≤ 2*M := by
      calc
        _ = ∑ _z ∈ C, (m+1) := by simp
        _ ≤ ∑ z ∈ C, (p z+q z) := by
          apply sum_le_sum
          intro z hz
          obtain ⟨_,hz1⟩ := alternatives hready (mem_filter.mp (hs hz)).1 hm rfl rfl
          rcases hz1 with he|⟨_,_,he⟩
          · exact he
          · exact le_trans (by omega) he
        _ = (∑ z ∈ C, p z) + (∑ z ∈ C, q z) := sum_add_distrib
        _ ≤ M+M := Nat.add_le_add hp hq
        _ = _ := (two_mul M).symm
    have cast : (C.card:ℝ) * ((m:ℝ)+1) ≤ 2*(M:ℝ) := by exact_mod_cast lo
    linarith

variable {s u : ℝ} {j v : ℕ}

theorem cropped_ready (L : ℕ) {P Q : Finset ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hs : 256 ≤ s) (hu : s ≤ u) (hr : Ready P Q ⌊u⌋₊ ⌊height b s j⌋₊ (tier j)) :
    Success b s u j (cropped L P) ∨ Success b s u j (cropped L Q) := by
  have claim (T : Finset ℕ) (ht : T ⊆ P ∪ Q)
      (hd : max (cropped L P u) (cropped L Q u) = cropped L T u) : Success b s u j (cropped L T) := by
    intro m hm hm'
    have pos : 0 ≤ factor (tier j) m := by
      have hm'' : (2:ℝ) ≤ m := by exact_mod_cast hm
      unfold factor
      split_ifs
      · have hp : (0:ℝ) < m := by linarith
        exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
      · positivity
    rw [← hd]
    apply le_trans _ (crop_compare L hr hm hm' (fit_radius hb hs hu hm))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (packing_mono (filter_subset_filter _ ht) _)) pos
  rcases le_total (cropped L P u) (cropped L Q u) with h|h
  · exact Or.inr (claim Q subset_union_right (max_eq_right h))
  · exact Or.inl (claim P subset_union_left (max_eq_left h))

theorem cropped_endpoint (L : ℕ) {P Q : Finset ℕ} {f g : ℕ → ℕ}
    (hL : Long) (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hs : 256 ≤ s) (hu : s ≤ u) (hu' : u ≤ (5/2:ℝ)^j * s) (hu'' : u ≤ 85*s)
    (hv : width s j ≤ (v:ℝ)) (hv' : (v:ℝ) < width s (j+1)) :
    Success 1 s u j (cropped L P) ∨ Success 1 s u j (cropped L Q) := by
  have ha := low_ratio (hs.trans hu) (v := v) (by unfold width at hv; linarith)
  have hh := high_ratio hs hv'
  have hb : Block v ⌊u⌋₊ (tier j) := by
    by_cases ht : tier j = 0
    · rw [ht]; exact block_zero ha
    exact hL s hs j (by omega) u hu hu'' v hv hv'
  exact cropped_ready L (by norm_num) hs hu (ready hf hg he ha hh hb)

#print axioms cropped_endpoint

end FreeShift
