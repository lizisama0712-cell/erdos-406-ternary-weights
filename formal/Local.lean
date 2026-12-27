import Reduction

/-! # 只假设输出的一段初始数字，以及大公比的加强结论 -/

namespace Ternary406

/-- 对任意不短于 L 的前缀成立。短前缀从它再次作平衡分割得到。 -/
theorem local_weight {a : ℤ} {r t L k : ℕ} (cert : DirectData L)
    (ha : Valid a) (hr : startAt a ≤ r) (ht : t%3 ≠ 0)
    (win : Window L (High a r t)) (hk : L ≤ k)
    (v q : ℤ) (_hv : -(3:ℤ)^k < 2*v ∧ 2*v < 3^k)
    (he : (t:ℤ) = v+3^k*q) : 19 ≤ wt a + wt v := by
  by_contra hw
  apply (cert a ha).excludes ha hr ht win
  intro m _ hm
  obtain ⟨b,c,hb,e⟩ := centered m v
  refine ⟨b,c+3^(k-m)*q,hb,?_,?_⟩
  · rw [he, e, mul_add (3^m:ℤ), ← mul_assoc (3^m:ℤ), ← pow_add,
        Nat.add_sub_of_le (hm.trans hk)]
    ring
  · rw [e, wt_split m b c hb] at hw
    omega

/-- 最低四个普通三进制位通过后，任意高位数字都不会改变这条障碍。 -/
theorem initial_result {L n : ℕ} (cert : DirectData L)
    (hn : 8 < n) (h4 : Initial (2^n) 4) :
    Even n ∧ ∃ (a : ℤ) (r t : ℕ), Valid a ∧ startAt a ≤ r ∧
      0 < t ∧ t%3 ≠ 0 ∧ (n:ℤ) = a + 3^r*(t:ℤ) ∧
      (-(3:ℤ)^r < 2*a ∧ 2*a < 3^r) ∧
      (Initial (2^n) (r+1+L) →
        ∀ v q : ℤ, (-(3:ℤ)^L < 2*v ∧ 2*v < 3^L) →
          (t:ℤ) = v+3^L*q → 19 ≤ wt a + wt v) := by
  obtain ⟨he,a,r,t,ha,hr,hp,ht,eq,hb⟩ := decomposition_of_initial n hn h4
  exact ⟨he,a,r,t,ha,hr,hp,ht,eq,hb,
    fun hw => local_weight cert ha hr ht (high_window_of_initial L he hw eq) le_rfl⟩

theorem center_weight (a : ℤ) (ha : Valid a) : wt a ≤ 2 := by
  have ho := wt_small 1 (by omega)
  have h2 := wt_digit 1 (-1) (by omega)
  have h3 := wt_digit 1 0 (by omega)
  have h8 := wt_digit 3 (-1) (by omega)
  norm_num at ho h2 h3 h8
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

/-- 当步长不小于窗口长度时，仅用普通权重表即得到更好的乘积界。 -/
theorem long_step {L n : ℕ} (cert : DirectData L) (hn : 8 < n)
    (h : Clean (2^n)) (k : ℕ) (hk : 0 < k) (hkL : L ≤ k)
    (s : ℤ) (hs : s = 1 ∨ s = -1) : 34 ≤ wt ((3^k-s)*(n:ℤ)) := by
  obtain ⟨he,a,r,t,ha,hr,_,ht,eq,hb⟩ := decomposition n hn h
  obtain ⟨v,q,hv,ev⟩ := centered k t
  have hc := center_weight a ha
  have hw := local_weight cert ha hr ht (high_window L he h eq) hkL v q hv ev
  rw [eq,ev]
  exact le_trans (by omega : 34 ≤ 2*wt v) (block_bound k hk s hs r a v q hb hv)

theorem long_segments {L n : ℕ} (cert : DirectData L) (hn : 8 < n)
    (h : Clean (2^n)) (k : ℕ) (hk : 0 < k) (hkL : L ≤ k)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    {j : ℕ} (rep : Segments k s j n) : 17 ≤ j := by
  have h1 := segments_bound k s hs rep
  have h2 := long_step cert hn h k hk hkL s hs
  omega

#print axioms initial_result
#print axioms long_step
#print axioms long_segments

end Ternary406
