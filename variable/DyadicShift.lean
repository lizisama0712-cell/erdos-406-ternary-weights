import WindowCount
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Nat.Log

/-! # 不预先限制步长的二进分段计数 -/
namespace FreeShift
open Finset

/-- 比较平移前后的整条三进制字，两端都补零。 -/
def distance (p n : ℕ) : ℕ :=
  let d := Nat.digits 3 (2^n)
  ((range (d.length+p)).filter (fun i =>
    ((List.replicate p 0 ++ d)[i]?).getD 0 ≠ (d[i]?).getD 0)).card

def admissible (K n : ℕ) : Prop := ∃ p : ℕ, 0 < p ∧ distance p n ≤ K

theorem low_le_distance {p n L : ℕ} (h : L ≤ p) :
    (low n L).card ≤ distance p n := by
  apply card_le_card
  intro i hi
  obtain ⟨h1,hd⟩ := mem_filter.mp hi
  have hip := (mem_range.mp h1).trans_le h
  let d := Nat.digits 3 (2^n)
  have hz : ((List.replicate p 0 ++ d)[i]?).getD 0 = 0 := by
    rw [List.getElem?_append_left (by simpa using hip)]
    simp [hip]
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  change ((List.replicate p 0 ++ d)[i]?).getD 0 ≠ ((Nat.digits 3 (2^n))[i]?).getD 0
  rw [hz,digit_list]
  exact Ne.symm hd

theorem layer (p R : ℕ) (hp : 0 < p) :
    ∃ i : ℕ, i ≤ R ∧ 2^i ≤ p ∧ (i = R ∨ p < 2*2^i) := by
  induction R with
  | zero => exact ⟨0,le_rfl,by rw [pow_zero]; omega,Or.inl rfl⟩
  | succ R ih =>
    by_cases hn : 2^(R+1) ≤ p
    · exact ⟨R+1, le_rfl,hn,Or.inl rfl⟩
    obtain ⟨i,hi,hp',hcase⟩ := ih
    refine ⟨i,by omega,hp',Or.inr ?_⟩
    rcases hcase with rfl|h
    · rwa [pow_succ', not_le] at hn
    exact h

def covers (K A : ℕ) : Prop :=
  ∀ (E : Finset ℕ) (W : ℕ), 0 < W →
    (∀ n ∈ E, ∃ p : ℕ, 0 < p ∧ p ≤ W ∧ distance p n ≤ K) →
    ∃ F : Finset ℕ, F.card ≤ A ∧
      ∀ n ∈ E, ∃ x ∈ F, x ≤ n ∧ n-x < 410*W

/-- 每个步长区间先得到指数区间，再应用低位稀疏性。尾区间由总范围单独处理。 -/
theorem global_by_interval {K R A B : ℕ} (hA : 1 ≤ A) (hlocal :
      ∀ {E : Finset ℕ} {L : ℕ} (a : ℕ), (∀ n ∈ E, a ≤ n ∧ n < a+820*L) →
        (∀ n ∈ E, (low n L).card ≤ K) → E.card ≤ B) (hcover : covers K A)
    (hsize : ∀ n : ℕ, admissible K n → n < 2^R) :
    {n | admissible K n}.Finite ∧
    {n | admissible K n}.ncard ≤ (R+1) * (A * B) := by
  classical
  have hf : {n | admissible K n}.Finite :=
    (finite_toSet (range (2^R))).subset (fun n h => mem_range.mpr (hsize n h))
  refine ⟨hf,?_⟩
  let E := hf.toFinset
  have hE (n : ℕ) : n ∈ E ↔ admissible K n := hf.mem_toFinset
  let parts := fun i : ℕ => E.filter (fun n =>
    ∃ p : ℕ, 2^i ≤ p ∧ (i = R ∨ p < 2*2^i) ∧ distance p n ≤ K)
  have he : {n | admissible K n}.ncard = E.card := by
    exact (Set.ncard_eq_toFinset_card _ hf)
  rw [he, ← card_range (R+1)]
  apply collect parts
  · intro n hn
    obtain ⟨p,hp,hd⟩ := (hE n).mp hn
    obtain ⟨i,hi,h1,h2⟩ := layer p R hp
    exact ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨hn,p,h1,h2,hd⟩⟩
  · intro i _
    have hl (n : ℕ) (hn : n ∈ parts i) : (low n (2^i)).card ≤ K := by
      obtain ⟨_,p,hp,_,hd⟩ := mem_filter.mp hn
      exact (low_le_distance hp).trans hd
    by_cases hi : i = R
    · apply le_trans (hlocal 0 _ hl) (Nat.le_mul_of_pos_left _ hA)
      intro n hn
      have h := hsize n ((hE n).mp (mem_filter.mp hn).1)
      rw [hi]
      omega
    have hcov (n : ℕ) (hn : n ∈ parts i) :
        ∃ p : ℕ, 0 < p ∧ p ≤ 2*2^i ∧ distance p n ≤ K := by
      obtain ⟨_,p,hp,hq,hd⟩ := mem_filter.mp hn
      exact ⟨p,lt_of_lt_of_le (by positivity) hp,(hq.resolve_left hi).le,hd⟩
    obtain ⟨F,hF,hc⟩ := hcover (parts i) (2*2^i) (by positivity) hcov
    let part := fun x => (parts i).filter (fun n => x ≤ n ∧ n-x < 410*(2*2^i))
    apply le_trans _ (Nat.mul_le_mul_right _ hF)
    apply collect part
    · intro n hn
      obtain ⟨x,hx,h1,h2⟩ := hc n hn
      exact ⟨x,hx,mem_filter.mpr ⟨hn,h1,h2⟩⟩
    · intro x _
      apply hlocal (L := 2^i) x
      · intro n hn
        obtain ⟨_,h1,h2⟩ := mem_filter.mp hn
        omega
      · exact fun n hn => hl n (mem_filter.mp hn).1

theorem global_count {K R A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (horbit : OrbitBound K B) (hcover : covers K A)
    (hsize : ∀ n : ℕ, admissible K n → n < 2^R) :
    {n | admissible K n}.Finite ∧
    {n | admissible K n}.ncard ≤ (R+1) * (A * intervalCost K B) := by
  exact global_by_interval hA (fun a => local_count horbit hB a) hcover hsize

#print axioms global_by_interval
#print axioms global_count

end FreeShift
