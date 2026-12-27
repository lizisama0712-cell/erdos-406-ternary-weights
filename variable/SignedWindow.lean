import CroppedSigned
import WeightedLocal
import WindowCount

/-! # 带符号的局部逆矩与区间界 -/
namespace Sparse406
open Finset Ternary Ternary.Weighted FreeShift

def Apart (W : ℕ) (E : Finset ℕ) :=
  ∀ x ∈ E, ∀ y ∈ E, x < y → 410*W ≤ y-x

variable {E F : Finset ℕ} {L W K : ℕ} {z : ℤ}

theorem Apart.mono (he : Apart W E) (hs : F ⊆ E) : Apart W F :=
  fun x hx y hy => he x (hs hx) y (hs hy)

theorem low_moment {B : ℕ → ℕ} (hw : 0 < W) (hz : ¬3 ∣ z)
    (hs : ∀ x ∈ E, ∀ y ∈ E, x < y → 1024*(y-x) ≤ L)
    (hd : Apart W E) (hb : ∀ n ∈ E, 1 ≤ B n)
    (h : ∀ n ∈ E, Fits W L (B n) z n) :
    (∑ n ∈ E, 1/(B n:ℝ)^alpha) ≤ 2000 := by
  have h1 : (1:ℝ) ≤ W := by exact_mod_cast hw
  by_cases hL : L ≤ 256*W
  · have he : E.card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      have h2 := hs x hx y hy
      have h3 := hs y hy x hx
      have h4 := hd x hx y hy
      have h5 := hd y hy x hx
      omega
    refine le_trans (b:=(∑ _n ∈ E, (1:ℝ))) (sum_le_sum ?_) ?_
    · intro n hn
      exact one_div_le_one_div_of_le zero_lt_one
        (Real.one_le_rpow (by exact_mod_cast hb n hn) alpha_pos.le) |>.trans (by norm_num)
    · simpa using (Nat.cast_le_one.mpr he : (E.card:ℝ) ≤ 1).trans (by norm_num : (1:ℝ) ≤ 2000)
  have hL' : 256*(W:ℝ) < L := by exact_mod_cast (show 256*W < L by omega)
  obtain ⟨P,hp,growth,hk⟩ := signed_profiles hw hz h
  let s := fun _ : ℕ => (256:ℝ)*W
  have hv : Valid (W:ℝ) s := valid_init _ (by linarith)
  have hrate : rate s 0 ≤ 410*W := by
    rw [rate, Nat.ceil_le]
    simp only [s,width,pow_zero,mul_one]
    push_cast
    linarith
  have cost (x : ℕ) (hx : x ∈ E) (i : ℕ) :
      1/(B x:ℝ)^alpha * bill (cropped L (P x)) s i ≤ 1 := by
    have hp' : (0:ℝ) < B x := by have := hb x hx; exact_mod_cast (by omega : 0 < B x)
    rw [bill,div_mul_eq_mul_div,one_mul,div_le_iff₀ (Real.rpow_pos_of_pos hp' _),one_mul]
    have ha : 0 ≤ discount i := by linarith [(discount_bounds i).1]
    refine Real.rpow_le_rpow (mul_nonneg ha (Nat.cast_nonneg _)) ?_ alpha_pos.le
    refine le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (discount_bounds i).2) ?_
    exact Nat.cast_le.mpr (hk x hx (s i) (by unfold s; linarith))
  rw [show (2000:ℝ) = 2000*1 by norm_num]
  apply local_induction (N := fun x => cropped L (P x)) (s := s) (L := L) (b := W)
    h1 (by linarith) _ _ _ _ growth (E.sup B) hv _ zero_le_one _ cost
  · intro x hx
    exact (hk x hx (s 0) (by unfold s; linarith)).trans (le_sup hx)
  · intro x hx y hy hlt
    exact_mod_cast hs x hx y hy hlt
  · intro x _
    positivity
  · intro x hx u hu hl
    exact cropped_pos (hp x hx) (by linarith) hl
  · exact fun _ _ => cropped_anti _ _
  · exact fun _ => hL'
  · exact fun x hx y hy hlt => hrate.trans (hd x hx y hy hlt)

noncomputable def price (K : ℕ) := ⌊2000*(K:ℝ)^alpha⌋₊
noncomputable def longPrice (K : ℕ) := 1230*1024*price K

theorem price_pos (hk : 1 ≤ K) : 1 ≤ price K := by
  apply Nat.le_floor
  have h : 1 ≤ (K:ℝ)^alpha := Real.one_le_rpow (by exact_mod_cast hk) alpha_pos.le
  push_cast
  linarith

theorem narrow (hw : 0 < W) (hk : 1 ≤ K) (hz : ¬3 ∣ z)
    (hs : ∀ x ∈ E, ∀ y ∈ E, x < y → 1024*(y-x) ≤ L)
    (hd : Apart W E) (h : ∀ n ∈ E, Fits W L K z n) : E.card ≤ price K := by
  have m := low_moment (B := fun _ => K) hw hz hs hd (fun _ _ => hk) h
  have hkp : (0:ℝ) < K := by exact_mod_cast hk
  apply Nat.le_floor
  rw [sum_const,nsmul_eq_mul,mul_one_div] at m
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hkp _)).mp m

theorem local_count (hw : 0 < W) (hk : 1 ≤ K) (hz : ¬3 ∣ z)
    (a : ℕ) (span : ∀ n ∈ E, a ≤ n ∧ n < a+1230*L)
    (hd : Apart W E) (h : ∀ n ∈ E, Fits W L K z n) : E.card ≤ longPrice K := by
  by_cases hl : L = 0
  · have he : E = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro x hx
      have := span x hx
      omega
    simp [he]
  let parts := fun i : ℕ => E.filter (fun x => 1024*(x-a)/L = i)
  unfold longPrice
  rw [← card_range (1230*1024)]
  apply collect parts
  · intro n hn
    have := span n hn
    refine ⟨1024*(n-a)/L,mem_range.mpr ?_,mem_filter.mpr ⟨hn,rfl⟩⟩
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < L)]
    omega
  · intro i _
    apply narrow hw hk hz (L:=L) _ (hd.mono (filter_subset _ _)) (fun n hn => h n (mem_filter.mp hn).1)
    intro x hx y hy hxy
    obtain ⟨ex,ix⟩ := mem_filter.mp hx
    obtain ⟨ey,iy⟩ := mem_filter.mp hy
    have h1 := Nat.mod_add_div (1024*(x-a)) L
    have h2 := Nat.mod_add_div (1024*(y-a)) L
    rw [ix] at h1
    rw [iy] at h2
    have h3 := Nat.mod_lt (1024*(y-a)) (by omega : 0 < L)
    have h4 := (span x ex).1
    omega

#print axioms low_moment
#print axioms local_count

end Sparse406
