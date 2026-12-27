import SignedWindow
import Diameter

/-! # 多重一次多项式的变量数归纳

每次把阈值 L 翻倍。低位条件在 L 处满足而在 2L 处失效的点，
同时具有一个减少变量的表示和一个局部低位上界。
-/

namespace Sparse406
open Finset Ternary

variable {z : ℤ} {d n W K L i A : ℕ} {E : Finset ℕ}

theorem Hit.reduce (h : Hit (d+1) W K z n) (hl : 0 < L)
    (hf : ¬Fits W L K z n) : Hit d (W+L) K z n := by
  obtain ⟨B,hB,hs⟩ := h
  rcases hB.low_or_reduce L with ⟨c,hc,he⟩|hr
  · have h3 : ¬3 ∣ c := by
      have hd : (3:ℤ) ∣ 3^L := dvd_pow_self _ hl.ne'
      exact fun h => hB.1 ((Int.ModEq.of_dvd hd he).dvd_iff.mp h)
    exact False.elim (hf ⟨c,B*z*2^n,hc,h3,hs,((he.symm.mul_right z).mul_right _)⟩)
  · exact ⟨B,hr,hs⟩

theorem Hit.base (h : Hit 0 W K z n) (L : ℕ) : Fits W L K z n := by
  obtain ⟨B,⟨hu,ps,hps,_,h⟩,hs⟩ := h
  have he : ps = [] := List.length_eq_zero_iff.mp (by omega)
  subst ps
  exact ⟨B,B*z*2^n,h,hu,hs,Int.ModEq.refl _⟩

/-- 对同一缩减维数的所有正高度参数统一有效。 -/
def Counts (d K A : ℕ) (z : ℤ) :=
  ∀ (W : ℕ), 0 < W → ∀ E : Finset ℕ, Apart W E → (∀ n ∈ E, Hit d W K z n) → E.card ≤ A

theorem Counts.initial (ind : Counts d K A z)
    (hw : 0 < W) (hd : Apart W E) (h : ∀ n ∈ E, Hit (d+1) W K z n)
    (hf : ∀ n ∈ E, ¬Fits W W K z n) : E.card ≤ 2*A := by
  obtain ⟨F,hF,sep,_,cnt⟩ := Adaptive.exists_packing E (410*W) 2 (by positivity) (by decide) hd
  apply cnt.trans
  apply Nat.mul_le_mul_left
  apply ind (W+W) (by omega) F
  · intro x hx y hy hxy
    have := sep x hx y hy hxy
    omega
  · intro n hn
    exact (h n (hF hn)).reduce hw (hf n (hF hn))

theorem Counts.layer (ind : Counts d K A z) (hz : ¬3 ∣ z) (hw : 0 < W) (hk : 1 ≤ K)
    (hl : W ≤ L) (hd : Apart W E) (h : ∀ n ∈ E, Hit (d+1) W K z n)
    (hy : ∀ n ∈ E, Fits W L K z n) (hf : ∀ n ∈ E, ¬Fits W (2*L) K z n) :
    E.card ≤ A*longPrice K := by
  obtain ⟨F,hF,sep,cov,_⟩ := Adaptive.exists_packing E 1 (1230*L) (by decide)
    (by omega) (by intros; omega)
  simp only [mul_one] at sep cov
  have hc : F.card ≤ A := by
    apply ind (3*L) (by omega) F
    · intro x hx y hy hxy
      have := sep x hx y hy hxy
      omega
    · intro n hn
      exact ((h n (hF hn)).reduce (by omega) (hf n (hF hn))).weaken (by omega)
  let parts := fun a : ℕ => E.filter (fun n => a ≤ n ∧ n < a+1230*L)
  refine le_trans (FreeShift.collect (I:=F) parts (longPrice K) ?_ ?_) (Nat.mul_le_mul_right _ hc)
  · intro n hn
    obtain ⟨a,ha,h1,h2⟩ := cov n hn
    exact ⟨a,ha,mem_filter.mpr ⟨hn,h1,by omega⟩⟩
  · intro a _
    apply local_count hw hk hz (L:=L) a _ (hd.mono (filter_subset _ _))
    · exact fun n hn => hy n (mem_filter.mp hn).1
    · exact fun n hn => (mem_filter.mp hn).2

theorem Counts.failed (ind : Counts d K A z) (hz : ¬3 ∣ z) (hw : 0 < W) (hk : 1 ≤ K)
    (hd : Apart W E) (h : ∀ n ∈ E, Hit (d+1) W K z n)
    (hf : ∀ n ∈ E, ¬Fits W (2^i*W) K z n) :
    E.card ≤ 2*A+i*(A*longPrice K) := by
  classical
  induction i generalizing E with
  | zero =>
    simp only [pow_zero,one_mul] at hf
    simpa using ind.initial hw hd h hf
  | succ i ih =>
    let L := 2^i*W
    have hl : W ≤ L := Nat.le_mul_of_pos_left _ (by positivity)
    let P := Fits W L K z
    have hn : ∀ n ∈ E, ¬Fits W (2*L) K z n := by
      simpa only [pow_succ',mul_assoc,L] using hf
    have hb := ih (E:=E.filter (fun n => ¬P n)) (hd.mono (filter_subset _ _))
      (fun n hn => h n (mem_filter.mp hn).1) (fun n hn => (mem_filter.mp hn).2)
    have ha := ind.layer hz hw hk hl (E:=E.filter P) (hd.mono (filter_subset _ _))
      (fun n hn => h n (mem_filter.mp hn).1) (fun n hn => (mem_filter.mp hn).2)
      (fun n hm => hn n (mem_filter.mp hm).1)
    have hc := card_filter_add_card_filter_not (s:=E) P
    rw [Nat.succ_mul i (A*longPrice K)]
    omega

noncomputable def allowance : ℕ → ℕ → ℕ
  | 0, K => price K
  | d+1, K =>
    2*allowance d K + (bands (d+1) K * allowance d K + 1)*longPrice K

theorem Counts.next (ind : Counts d K A z) (hz : ¬3 ∣ z) (hk : 1 ≤ K) :
    Counts (d+1) K (2*A+(bands (d+1) K*A+1)*longPrice K) z := by
  classical
  intro W hw E hd h
  let i := bands (d+1) K
  let L := 2^i * W
  let P := Fits W L K z
  have hb := ind.failed hz hw hk (i:=i) (E:=E.filter fun n => ¬P n)
    (hd.mono (filter_subset _ _)) (fun n hn => h n (mem_filter.mp hn).1)
    (fun n hn => (mem_filter.mp hn).2)
  have ha : (E.filter P).card ≤ longPrice K := by
    by_cases he : E.Nonempty
    · let a := E.min' he
      have ha : a ∈ E := min'_mem _ he
      have hspan (n) (hn : n ∈ E.filter P) : a ≤ n ∧ n < a+1230*L := by
        have hn' := (mem_filter.mp hn).1
        have hlo : a ≤ n := E.min'_le _ hn'
        have hhi : n-a < 410*L := Hit.distance hw hk hz (h a ha) (h n hn') hlo
        omega
      exact local_count hw hk hz a hspan (hd.mono (filter_subset _ _))
        (fun n hn => (mem_filter.mp hn).2)
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hc := card_filter_add_card_filter_not (s:=E) P
  change E.card ≤ 2*A+(i*A+1)*longPrice K
  rw [add_mul,one_mul,mul_assoc]
  omega

theorem counts (hz : ¬3 ∣ z) (hk : 1 ≤ K) (d : ℕ) : Counts d K (allowance d K) z := by
  induction d with
  | zero =>
    intro W hw E hd h
    let L := 1024*(E.sup id)
    have hs (x) (_ : x ∈ E) (y) (hy : y ∈ E) (_ : x < y) : 1024*(y-x) ≤ L :=
      Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) (le_sup (f:=id) hy))
    exact narrow hw hk hz hs hd (fun n hn => (h n hn).base L)
  | succ d ih => exact ih.next hz hk

theorem count_all (hw : 0 < W) (hk : 1 ≤ K) (hz : ¬3 ∣ z)
    (h : ∀ n ∈ E, Hit d W K z n) : E.card ≤ (410*W)*allowance d K := by
  obtain ⟨F,hF,sep,_,cnt⟩ := Adaptive.exists_packing E 1 (410*W)
    (by decide) (by positivity) (by intros; omega)
  simp only [mul_one] at sep
  exact cnt.trans (Nat.mul_le_mul_left _ (counts hz hk d W hw F sep (fun n hn => h n (hF hn))))

theorem cube_count (hw : 0 < W) (hk : 1 ≤ K) (hz : ¬3 ∣ z) (d : ℕ) :
    {n | Hit d W K z n}.Finite ∧ {n | Hit d W K z n}.ncard ≤ (410*W)*allowance d K := by
  have hs : {n | Hit d W K z n}.Finite := by
    by_contra hh
    obtain ⟨S,hS,he⟩ := Set.Infinite.exists_subset_card_eq hh ((410*W)*allowance d K+1)
    have := count_all hw hk hz (d:=d) (E:=S) (fun n hn => hS hn)
    omega
  refine ⟨hs,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hs]
  exact count_all hw hk hz (fun n hn => (hs.mem_toFinset.mp hn : Hit d W K z n))

#print axioms cube_count

end Sparse406
