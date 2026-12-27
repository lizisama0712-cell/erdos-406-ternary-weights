import Local

/-! # 任意偶数预算的局部定理
把输入限制在一个剩余类上。平衡三进制中任意高位均可更改。
-/

namespace Ternary406

def BudgetData (b L : ℕ) : Prop :=
  ∀ a : ℤ, Valid a → Report a 216 L (fun v => wt a + wt v ≤ 2*b)

theorem original_budget {L : ℕ} (h : DirectData L) : BudgetData 9 L := h

theorem local_budget {b L : ℕ} (cert : BudgetData b L)
    {a x y : ℤ} {r t : ℕ} (ha : Valid a) (hr : startAt a ≤ r)
    (ht : t%3 ≠ 0) (win : Window L (High a r t))
    (e : (t:ℤ) = x+3^L*y) : 2*b+1 ≤ wt a + wt x := by
  by_contra small
  apply (cert a ha).excludes ha hr ht win
  intro m _ hm
  obtain ⟨v,q,hv,eq⟩ := centered m x
  refine ⟨v,q+3^(L-m)*y,hv,?_,?_⟩
  · rw [e,eq,mul_add (3^m:ℤ), ← mul_assoc (3^m:ℤ), ← pow_add, Nat.add_sub_of_le hm]
    ring
  · rw [eq,wt_split m v q hv] at small
    omega

theorem local_residue {b L : ℕ} (cert : BudgetData b L)
    {a x : ℤ} {r t : ℕ} (ha : Valid a) (hr : startAt a ≤ r)
    (ht : t%3 ≠ 0) (hb : -(3:ℤ)^r < 2*a ∧ 2*a < 3^r)
    (win : Window L (High a r t)) (hx : a+3^r*(t:ℤ) ≡ x [ZMOD 3^(r+L)]) :
    2*b+1 ≤ wt x := by
  obtain ⟨u,hu⟩ := hx.dvd
  have he : x = a+3^r*((t:ℤ)+3^L*u) := by
    rw [pow_add] at hu
    linear_combination hu
  rw [he,wt_split r a _ hb]
  exact local_budget (y := -u) cert ha hr ht win (by ring)

theorem local_full {b L n : ℕ} (cert : BudgetData b L)
    (hn : 8 < n) (h4 : Initial (2^n) 4) :
    Even n ∧ ∃ (a : ℤ) (r t : ℕ), Valid a ∧ startAt a ≤ r ∧
      0 < t ∧ t%3 ≠ 0 ∧ (n:ℤ) = a + 3^r*(t:ℤ) ∧
      (Initial (2^n) (r+1+L) →
        ∀ x : ℤ, (n:ℤ) ≡ x [ZMOD 3^(r+L)] → 2*b+1 ≤ wt x) := by
  obtain ⟨he,a,r,t,ha,hr,hp,ht,eq,hb⟩ := decomposition_of_initial n hn h4
  refine ⟨he,a,r,t,ha,hr,hp,ht,eq,?_⟩
  intro init x hx
  rw [eq] at hx
  exact local_residue cert ha hr ht hb (high_window_of_initial L he init eq) hx

theorem exponent_bound {b L n : ℕ} (cert : BudgetData b L)
    (hn : 8 < n) (h : Clean (2^n)) : 2*b+2 ≤ wt n := by
  obtain ⟨he,a,r,t,ha,hr,_,ht,eq,hb⟩ := decomposition n hn h
  have p := wt_parity n
  have e := Nat.even_iff.mp he
  have lo := local_residue (x := n) cert ha hr ht hb (high_window L he h eq)
    (by rw [← eq])
  omega

theorem step_budget {b L n : ℕ} (cert : BudgetData b L)
    (hn : 8 < n) (h : Clean (2^n)) (k : ℕ) (hk : 0 < k) (hkL : L ≤ k)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    4*b-2 ≤ wt ((3^k-s)*(n:ℤ)) := by
  obtain ⟨he,a,r,t,ha,hr,_,ht,eq,hb⟩ := decomposition n hn h
  obtain ⟨v,q,hv,ev⟩ := centered k t
  have hc := center_weight a ha
  have et : (t:ℤ) = v + 3^L*(3^(k-L)*q) := by
    rw [ev,← mul_assoc,← pow_add,Nat.add_sub_of_le hkL]
  have hw := local_budget cert ha hr ht (high_window L he h eq) et
  rw [eq,ev]
  exact le_trans (by omega : 4*b-2 ≤ 2*wt v) (block_bound k hk s hs r a v q hb hv)

theorem full_step {b L n : ℕ} (cert : BudgetData b L)
    (hn : 8 < n) (h : Clean (2^n)) :
    ∃ (a : ℤ) (r t : ℕ), Valid a ∧ startAt a ≤ r ∧
      0 < t ∧ t%3 ≠ 0 ∧ (n:ℤ) = a + 3^r*(t:ℤ) ∧
      ∀ k : ℕ, 0 < k → r+L ≤ k → ∀ s : ℤ, s = 1 ∨ s = -1 →
        4*b+2 ≤ wt ((3^k-s)*(n:ℤ)) := by
  obtain ⟨he,a,r,t,ha,hr,hp,ht,eq,hb⟩ := decomposition n hn h
  refine ⟨a,r,t,ha,hr,hp,ht,eq,?_⟩
  intro k hk hkL s hs
  obtain ⟨v,q,hv,ev⟩ := centered k n
  have hx : a+3^r*(t:ℤ) ≡ v [ZMOD 3^(r+L)] := by
    refine Int.modEq_iff_dvd.mpr ⟨-(3^(k-(r+L))*q),?_⟩
    rw [← eq,ev,mul_neg,← mul_assoc,← pow_add,Nat.add_sub_of_le hkL]
    ring
  have hw := local_residue cert ha hr ht hb (high_window L he h eq) hx
  rw [ev]
  have bd := (both_cuts k hk s hs k v q hv).1
  rw [double_block k s hs v hv] at bd
  omega

#print axioms local_full
#print axioms exponent_bound
#print axioms step_budget
#print axioms full_step

end Ternary406
