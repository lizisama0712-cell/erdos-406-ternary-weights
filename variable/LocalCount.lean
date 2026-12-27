import LocalOrbit
import WeightedLocal
import WindowCount

/-! # 任意起点的指数区间中，低位非零数的 9.99 次幂计数界 -/
namespace FreeShift
open Finset Ternary Ternary.Weighted

noncomputable def unitCost (K : ℕ) : ℝ := ((K:ℝ)+1)^alpha

theorem unitCost_one (K : ℕ) : 1 ≤ unitCost K :=
  Real.one_le_rpow (by simp) alpha_pos.le

theorem narrow_bound {E : Finset ℕ} {L K : ℕ}
    (hs : ∀ x ∈ E, ∀ y ∈ E, x < y → 1024*(y-x) ≤ L)
    (hd : ∀ x ∈ E, ∀ y ∈ E, x < y → 410 ≤ y-x)
    (h : ∀ n ∈ E, (low n L).card ≤ K) : (E.card:ℝ) ≤ 2000*unitCost K := by
  by_cases hL : L ≤ 256
  · have he : E.card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      have h1 := hs x hx y hy
      have h2 := hs y hy x hx
      omega
    exact (Nat.cast_le_one.mpr he).trans (by linarith [unitCost_one K])
  have hL' : (256:ℝ) < L := by exact_mod_cast (show 256 < L by omega)
  let s := fun _ : ℕ => (256:ℝ)*1
  have hv : Valid 1 s := valid_init 1 (by norm_num)
  have hd' : rate s 0 ≤ 410 := by
    rw [rate, Nat.ceil_le]
    norm_num [s,width]
  have cost (x : ℕ) (hx : x ∈ E) (i : ℕ) :
      (1:ℝ) * bill (resolution L x) s i ≤ unitCost K := by
    rw [one_mul,bill,unitCost]
    have ha : 0 ≤ discount i := by linarith [(discount_bounds i).1]
    refine Real.rpow_le_rpow (mul_nonneg ha (Nat.cast_nonneg _)) ?_ alpha_pos.le
    refine le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (discount_bounds i).2) ?_
    have h1 : resolution L x (s i) ≤ K := (resolution_bound L x _).trans (h x hx)
    exact (Nat.cast_le.mpr h1).trans (by linarith)
  have hh : ∑ _x ∈ E, (1:ℝ) ≤ 2000*unitCost K := by
    apply local_induction (N := resolution L) (s := s) (L := L) (b := 1)
      (by norm_num) (by linarith) _ _ _ _ (resolution_growth L E) K hv _ _ _ cost
    · exact fun x hx => (resolution_bound L x _).trans (h x hx)
    · intro x hx y hy hlt
      exact_mod_cast hs x hx y hy hlt
    · exact fun _ _ => zero_le_one
    · exact fun x _ u hu hl => resolution_pos _ _ u (by linarith) hl
    · exact fun x _ => cropped_anti _ _
    · intro i
      simpa [s] using hL'
    · exact zero_le_one.trans (unitCost_one K)
    · exact fun x hx y hy hlt => hd'.trans (hd x hx y hy hlt)
  simpa using hh

theorem narrow_all {E : Finset ℕ} {L K : ℕ}
    (hs : ∀ x ∈ E, ∀ y ∈ E, x < y → 1024*(y-x) ≤ L)
    (h : ∀ n ∈ E, (low n L).card ≤ K) :
    (E.card:ℝ) ≤ 410*(2000*unitCost K) := by
  have hh := sum_thin E 1 410 (by decide) (by decide)
    (by intros; omega) (fun _ => (1:ℝ)) (2000*unitCost K) (by
      intro F inc sep
      have hF := narrow_bound (E:=F) (K:=K) (L:=L)
        (fun x hx y hy => hs x (inc hx) y (inc hy)) (by simpa using sep)
        (fun x hx => h x (inc hx))
      simpa using hF)
  simpa using hh

noncomputable def localPrice (K : ℕ) := 820*1024*⌊410*(2000*unitCost K)⌋₊

theorem price_ge_one (K : ℕ) : 1 ≤ localPrice K := by
  have he : 1 ≤ ⌊410*(2000*unitCost K)⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [unitCost_one K]
  unfold localPrice
  omega

theorem price_bound (K : ℕ) : (localPrice K:ℝ) ≤ 688537600000*unitCost K := by
  have hp : 0 ≤ unitCost K := zero_le_one.trans (unitCost_one K)
  unfold localPrice
  push_cast
  linarith [Nat.floor_le (show 0 ≤ 410*(2000*unitCost K) by positivity)]

theorem low_interval {E : Finset ℕ} {L K : ℕ} (a : ℕ)
    (span : ∀ n ∈ E, a ≤ n ∧ n < a+820*L)
    (h : ∀ n ∈ E, (low n L).card ≤ K) : E.card ≤ localPrice K := by
  by_cases hl : L = 0
  · have he : E = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro x hx
      have := span x hx
      omega
    simp [he]
  let parts := fun i : ℕ => E.filter (fun x => 1024*(x-a)/L = i)
  unfold localPrice
  rw [← card_range (820*1024)]
  apply collect parts
  · intro n hn
    have := span n hn
    refine ⟨1024*(n-a)/L,mem_range.mpr ?_,mem_filter.mpr ⟨hn,rfl⟩⟩
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < L)]
    omega
  · intro i _
    apply Nat.le_floor
    apply narrow_all (L:=L) _ (fun n hn => h n (mem_filter.mp hn).1)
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

#print axioms low_interval

end FreeShift
