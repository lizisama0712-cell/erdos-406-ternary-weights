import Cropped
import SignedSum

/-! # 带符号的截断轨道

使用完整的平衡三进制展开。低位拥挤度只通过模 3^L 的同余来控制。
局部的精确比较改编自 Ternary.Signed.Scales,
© 2026 Jorge Camarero Vera, MIT license in NOTICE.md.
-/
namespace Sparse406
open Finset Ternary Ternary.Scale Ternary.Signed Ternary.Word Ternary.Weighted FreeShift

variable {P Q : Finset ℕ} {f g : ℕ → ℤ} {x y z : ℤ} {W L K v j : ℕ} {s u : ℝ}

theorem signed_endpoint (L : ℕ) (hw : 0 < W)
    (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (hs : 256*(W:ℝ) ≤ s) (hu : s ≤ u) (hu' : u ≤ (5/2:ℝ)^j * s) (hu'' : u ≤ 85*s)
    (hv : width s j ≤ (v:ℝ)) (hv' : (v:ℝ) < width s (j+1)) :
    Success W s u j (cropped L P) ∨ Success W s u j (cropped L Q) := by
  have hw' : (1:ℝ) ≤ W := by exact_mod_cast hw
  have hs' : 256 ≤ s := by linarith
  have ha := Signed.low_ratio hw (hs.trans hu) (v := v) (by unfold width at hv; linarith)
  have hh := Signed.high_ratio (W := W) hs' hv'
  have hb : Whole W v ⌊u⌋₊ (tier j) := by
    by_cases ht : tier j = 0
    · rw [ht]; exact Signed.block_zero ha
    exact Signed.long hw hs (by omega) hu hu'' hv hv'
  exact cropped_ready L (Nat.cast_nonneg _) hs' hu (Signed.ready hf hg he ha hh hb)

theorem scaled (hf : Uniform P f 1) (hx : x.natAbs ≤ 3^W) (hu : ¬3 ∣ x) :
    Admissible W P (fun i => x*f i) ∧
    total P (fun i => x*f i) = x*total P f := by
  have hp : x ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  have hn : ¬ 3 ∣ x.natAbs := fun h => hu (Int.natAbs_dvd_natAbs.mp h)
  refine ⟨⟨x.natAbs,Int.natAbs_pos.mpr hp,hx,hn,?_⟩,?_⟩
  · intro i hi
    simp [Int.natAbs_mul,hf i hi]
  · simp [total,mul_sum,mul_assoc]

theorem join_low (hf : Uniform P f 1) (he : total P f ≡ x [ZMOD (3:ℤ)^L]) :
    ∃ Q g, Uniform Q g 1 ∧ total Q g = x ∧ ∀ i ∈ Q, i < L → i ∈ P := by
  let R := below P L
  have hr : (3:ℤ)^L ∣ x - total R f := by
    have ha : (3:ℤ)^L ∣ total (above P L) f :=
      divides f (fun _ h => (mem_above.mp h).2)
    have hs := dvd_add he.dvd ha
    have ht : total P f = total R f + total (above P L) f := parts P f L
    rwa [show x - total P f + total (above P L) f = x - total R f by omega] at hs
  obtain ⟨z,hz⟩ := hr
  obtain ⟨S,k,hk,hs⟩ := balanced z
  let T := S.image (fun i => L+i)
  let g := fun i => if i < L then f i else k (i-L)
  have hl (i) (hi : i ∈ R) : i < L := (mem_below.mp hi).2
  have hu (i) (hi : i ∈ T) : L ≤ i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    omega
  refine ⟨R ∪ T,g,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · simpa [g,hl _ h] using hf i (mem_below.mp h).1
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      simpa [g] using hk j hj
  · have hd : Disjoint R T := disjoint_left.mpr (fun i hi hi' => (hl i hi).not_ge (hu i hi'))
    have ha : total R g = total R f := sum_congr rfl (fun i hi => by simp [g,hl i hi])
    have hb : total T g = 3^L*total S k := by
      unfold total T
      rw [sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h),mul_sum]
      apply sum_congr rfl
      intro i _
      simp [g,pow_add]
      ring
    have hc : total (R ∪ T) g = total R g + total T g := sum_union hd
    rw [hc,ha,hb,hs,← hz]
    ring
  · intro i hi hi'
    rcases mem_union.mp hi with h|h
    · exact (mem_below.mp h).1
    · exact False.elim (hi'.not_ge (hu i h))

def Fits (W L K : ℕ) (z : ℤ) (n : ℕ) : Prop :=
  ∃ c A : ℤ, c.natAbs ≤ 3^W ∧ ¬3 ∣ c ∧ Short 0 K A ∧
    A ≡ c*z*2^n [ZMOD (3:ℤ)^L]

theorem unit_mul (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) : ¬3 ∣ x*y :=
  fun h => (Int.prime_three.dvd_or_dvd h).elim hx hy

theorem unit_pow (n : ℕ) : ¬(3:ℤ) ∣ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    exact unit_mul ih (by norm_num)

theorem bottom (he : ¬3 ∣ total P f) : 0 ∈ P := by
  by_contra h
  apply he
  have hd : (3:ℤ)^1 ∣ total P f := by
    apply divides
    intro i hi
    by_contra! ht
    exact h (by rwa [show i = 0 by omega] at hi)
  simpa using hd

theorem Fits.model {n : ℕ} (h : Fits W L K z n) (hz : ¬3 ∣ z) :
    ∃ (c : ℤ) (P : Finset ℕ) (f : ℕ → ℤ), c.natAbs ≤ 3^W ∧ ¬3 ∣ c ∧ Uniform P f 1 ∧
      total P f = c*z*2^n ∧ 0 ∈ P ∧ ∀ u : ℝ, 1 ≤ u → cropped L P u ≤ K := by
  obtain ⟨c,A,hc,hc3,⟨k,hk,d,e,hd,ha⟩,he⟩ := h
  obtain ⟨R,g,hg,hr⟩ := balanced A
  obtain ⟨P,f,hf,hx,hp⟩ := join_low hg (hr.symm ▸ he : total R g ≡ c*z*2^n [ZMOD (3:ℤ)^L])
  refine ⟨c,P,f,hc,hc3,hf,hx,bottom (by rw [hx]; exact unit_mul (unit_mul hc3 hz) (unit_pow n)),?_⟩
  intro u hu
  have hs : 0+1 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu)
  refine le_trans ?_ ((normalization hg (hr.trans ha.symm) hd hs).trans hk)
  apply packing_mono
  intro i hi
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  exact hp i h1 (by omega)

theorem signed_profiles {E : Finset ℕ} {B : ℕ → ℕ} (hw : 0 < W) (hz : ¬3 ∣ z)
    (h : ∀ n ∈ E, Fits W L (B n) z n) :
    ∃ P : ℕ → Finset ℕ, (∀ x ∈ E, 0 ∈ P x) ∧
      PairGrowth E W (fun x => cropped L (P x)) ∧
      ∀ x ∈ E, ∀ u : ℝ, 1 ≤ u → cropped L (P x) u ≤ B x := by
  choose! c P f hm using fun n hn => (h n hn).model hz
  refine ⟨P, fun n hn => (hm n hn).2.2.2.2.1, ?_,fun n hn => (hm n hn).2.2.2.2.2⟩
  intro s hs j a hsa ha hu' x hx y hy hxy hv hv'
  obtain ⟨hcx,hux,hfx,hex,_⟩ := hm x hx
  obtain ⟨hcy,huy,hfy,hey,_⟩ := hm y hy
  obtain ⟨ha',he⟩ := scaled hfx hcy huy
  obtain ⟨hb',hd⟩ := scaled hfy hcx hux
  refine signed_endpoint L hw ha' hb' ?_ hs hsa ha hu' hv hv'
  rw [he,hd,hex,hey,show (2:ℤ)^y = 2^(y-x)*2^x by rw [← pow_add, Nat.sub_add_cancel hxy.le]]
  ring

#print axioms signed_profiles

end Sparse406
