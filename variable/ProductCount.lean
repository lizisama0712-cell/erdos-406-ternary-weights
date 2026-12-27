import CubeMoment

/-! # 将稀疏因子乘积嵌入多重一次多项式族 -/
namespace Sparse406
open Finset

variable {d h k K J : ℕ} {x z : ℤ}

theorem one_factor {a : ℤ} {c : ℕ → ℤ} {p : ℕ → ℕ} (ha : a.natAbs = 1)
    (hp : ∀ i < h, 0 < p i ∧ (c i).natAbs ≤ 1) :
    Allowed h 0 (a + ∑ i ∈ range h, c i*3^(p i)) := by
  induction h with
  | zero =>
    simp only [range_zero,sum_empty,add_zero]
    have hu : ¬(3:ℤ) ∣ a := by
      rw [← Int.natAbs_dvd_natAbs, ha]
      decide
    exact ⟨hu,[],le_rfl,by simp,by rw [Cube]; simp [ha]⟩
  | succ h ih =>
    obtain ⟨hu,qs,hq,hqs,hc⟩ := ih (fun i hi => hp i (by omega))
    obtain ⟨hp',hw⟩ := hp h (by omega)
    rw [sum_range_succ, ← add_assoc]
    have hd : (3:ℤ) ∣ c h * 3^(p h) := dvd_mul_of_dvd_right (dvd_pow_self _ hp'.ne') _
    refine ⟨fun hx => hu (by simpa using dvd_sub hx hd),
      p h :: qs,by simp; omega,?_,_,c h,hc,Cube.constant _ (by simpa using hw),?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hp'
      · exact hqs i hi
    · ring

/-- 各因子内部也允许重复次数，零系数占一个名额。 -/
def Product (d : ℕ) (x : ℤ) : Prop :=
  ∃ (k : ℕ) (m : ℕ → ℕ) (a : ℕ → ℤ) (c : ℕ → ℕ → ℤ) (p : ℕ → ℕ → ℕ),
    (∑ i ∈ range k, m i) ≤ d ∧
    (∀ i < k, (a i).natAbs = 1 ∧ ∀ j < m i, 0 < p i j ∧ (c i j).natAbs ≤ 1) ∧
    x = ∏ i ∈ range k, (a i + ∑ j ∈ range (m i), c i j*3^(p i j))

theorem Product.allowed (hx : Product d x) : Allowed d 0 x := by
  obtain ⟨k,m,a,c,p,hs,hc,rfl⟩ := hx
  have result (t : ℕ) (ht : t ≤ k) :
      Allowed (∑ i ∈ range t, m i) 0
        (∏ i ∈ range t, (a i + ∑ j ∈ range (m i), c i j*3^(p i j))) := by
    induction t with
    | zero =>
      simp only [range_zero,sum_empty,prod_empty]
      exact ⟨by norm_num,[],le_rfl,by simp,by rw [Cube]; norm_num⟩
    | succ t ih =>
      rw [sum_range_succ,prod_range_succ]
      obtain ⟨ha,h⟩ := hc t ht
      exact (ih (by omega)).mul (one_factor ha h)
  obtain ⟨hu,qs,hq,hs'⟩ := result k le_rfl
  exact ⟨hu,qs,hq.trans hs,hs'⟩

def Possible (d K : ℕ) (z : ℤ) (n : ℕ) : Prop :=
  ∃ B, Product d B ∧ Short 0 K (B*z*2^n)

theorem Possible.hit {n : ℕ} (h : Possible d K z n) : Hit d 0 K z n := by
  obtain ⟨B,hB,hs⟩ := h
  exact ⟨B,hB.allowed,hs⟩

theorem product_count (hz : z ≠ 0) (hk : 1 ≤ K) (hj : K ≤ 2^J) (d : ℕ) :
    {n | Possible d K z n}.Finite ∧ ({n | Possible d K z n}.ncard:ℝ) ≤ major d K J := by
  obtain ⟨hf,hc⟩ := explicit_count hz hk hj d
  have inc : {n | Possible d K z n} ⊆ {n | Hit d 0 K z n} := fun _ hn => Possible.hit hn
  exact ⟨hf.subset inc,(Nat.cast_le.mpr (Set.ncard_le_ncard inc hf)).trans hc⟩

theorem product_moment (d : ℕ) :
    ∃ C : ℝ, ∀ (z : ℤ), z ≠ 0 → ∀ v : ℕ → ℕ, (∀ n, 0 < v n) →
      (∀ n, Possible d (v n) z n) →
      Summable (fun n : ℕ => 1/(v n:ℝ)^(10+11*d)) ∧
      (∑' n : ℕ, 1/(v n:ℝ)^(10+11*d)) ≤ C := by
  obtain ⟨C,h⟩ := uniform_moment d
  exact ⟨C,fun u hu v hv hc => h u hu v hv (fun n => (hc n).hit)⟩

#print axioms product_count
#print axioms product_moment

end Sparse406
