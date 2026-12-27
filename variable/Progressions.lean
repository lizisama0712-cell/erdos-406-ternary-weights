import Strip

/-! # 步长互不相关的带符号等差段

每段消去一个公比因子，保留两个端点。表示的长度、起点和公比方向都可变。
-/
namespace Sparse406
open Finset

variable {z s e x y : ℤ} {p b l d h K V : ℕ}

theorem Allowed.mul (hx : Allowed d 0 x) (hy : Allowed h 0 y) :
    Allowed (d+h) 0 (x*y) := by
  obtain ⟨hu,ps,hd,hps,hx⟩ := hx
  obtain ⟨hv,qs,hh,hqs,hy⟩ := hy
  refine ⟨unit_mul hu hv,ps ++ qs,by rw [List.length_append]; omega,?_,hx.mul hy⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (hps i) (hqs i)

theorem binomial (hs : s.natAbs ≤ 1) (hp : 0 < p) :
    Allowed 1 0 (1-s*3^p) := by
  have h : (3:ℤ) ∣ s*3^p := dvd_mul_of_dvd_right (dvd_pow_self _ hp.ne') _
  have hu : ¬(3:ℤ) ∣ 1-s*3^p := by
    intro he
    have := dvd_add he h
    norm_num at this
  refine ⟨hu,[p],le_rfl,by simpa,1,-s,?_,?_,by ring⟩
  · rw [Cube]; norm_num
  · rw [Cube]; simpa

def line (e s : ℤ) (b p l : ℕ) : ℤ := e*3^b * ∑ j ∈ range l, (s*3^p)^j

theorem endpoint (he : e.natAbs ≤ 1) (hs : s.natAbs ≤ 1) (b p l : ℕ) :
    Short 0 2 ((1-s*3^p)*line e s b p l) := by
  have ht : (1-s*3^p)*(∑ j ∈ range l, (s*3^p)^j) = 1 - (s*3^p)^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,mul_add,ih,pow_succ]
      ring
  have h1 : Short 0 1 (e*3^b) := Short.one (by simpa) _
  have h2 : Short 0 1 (-(e*s^l)*3^(b+p*l)) := by
    apply Short.one
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow,pow_zero]
    simpa using Nat.mul_le_mul he (Nat.pow_le_pow_left hs l)
  unfold line
  rw [mul_left_comm,ht,mul_pow,← pow_mul]
  convert h1.add h2 using 1
  ring

def FewLines (h : ℕ) (z : ℤ) : Prop :=
  ∃ (e s : ℕ → ℤ) (b p l : ℕ → ℕ),
    (∀ i < h, (e i).natAbs ≤ 1 ∧ (s i).natAbs ≤ 1 ∧ 0 < p i) ∧
    z = ∑ i ∈ range h, line (e i) (s i) (b i) (p i) (l i)

theorem FewLines.compress (hx : FewLines h x) :
    ∃ B, Allowed h 0 B ∧ Short 0 (h*2^h) (B*x) := by
  obtain ⟨e,s,b,p,l,hc,rfl⟩ := hx
  induction h with
  | zero =>
    have ho : Allowed 0 0 1 := by
      refine ⟨by norm_num,[],le_rfl,by simp,?_⟩
      rw [Cube]; norm_num
    exact ⟨1,ho,by simpa using Short.zero 0 0⟩
  | succ h ih =>
    obtain ⟨B,hB,hw⟩ := ih (fun i hi => hc i (by omega))
    obtain ⟨he,hs,hp⟩ := hc h (by omega)
    have hD := binomial hs hp
    have hz := (hD.spread hw).add (hB.spread (endpoint he hs (b h) (p h) (l h)))
    refine ⟨B*(1-s h*3^(p h)),hB.mul hD,?_⟩
    rw [sum_range_succ]
    convert hz using 1
    · rw [pow_succ]; ring
    · ring

theorem unrelated_steps (hh : 1 ≤ h) :
    {n : ℕ | FewLines h (2^n)}.Finite ∧
    {n : ℕ | FewLines h (2^n)}.ncard ≤ 410*allowance h (h*2^h) := by
  have hk : 1 ≤ h*2^h := by simpa using Nat.mul_le_mul hh (Nat.one_le_pow h 2 (by decide))
  have inc : {n : ℕ | FewLines h (2^n)} ⊆ {n | Hit h 0 (h*2^h) 1 n} := by
    intro n hn
    obtain ⟨B,hB,hs⟩ := FewLines.compress hn
    exact ⟨B,hB,by simpa using hs⟩
  obtain ⟨hf,hc⟩ := uniform_count (one_ne_zero : (1:ℤ) ≠ 0) hk h
  exact ⟨hf.subset inc,(Set.ncard_le_ncard inc hf).trans hc⟩

#print axioms FewLines.compress
#print axioms unrelated_steps

end Sparse406
