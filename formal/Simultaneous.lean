import Product

/-! # 所有步长共用一个有限初始窗口
上界只引用有限数据假设。D0 是 6 位或 4 位算法给出的窗口上界。
-/
namespace Ternary406

def ShortData (R D0 : ℕ) : Prop :=
  ∀ a : ℤ, Valid a → ∀ k : ℕ, 0 < k → k < width a →
    ∀ s : ℤ, s = 1 ∨ s = -1 →
      Report a R D0 (fun v => wt ((3^k-s)*v) ≤ 16)

theorem five_short (cert : FoldData) : ShortData 200 200 := cert

theorem local_product {R D0 L : ℕ} (rad : RadiusData) (cert : ShortData R D0)
    {a x y : ℤ} {r t : ℕ} (ha : Valid a) (hr : startAt a ≤ r) (ht : t%3 ≠ 0)
    (hD : D0 ≤ L) (hw : width a ≤ L) (win : Window L (High a r t))
    (e : (t:ℤ) = x+3^L*y) (k : ℕ) (hk : 0 < k)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    18 ≤ wt ((3^k-s)*x) := by
  by_contra hsmall
  have even : Even ((3:ℤ)^k-s) := by
    obtain ⟨u,hu⟩ := pow_odd k
    rw [Int.even_iff]; omega
  have H : wt ((3^k-s)*x) ≤ 16 := by
    have h1 := wt_parity ((3^k-s)*x)
    have h2 := Int.even_iff.mp (even.mul_right x)
    omega
  have trunc (m : ℕ) (hm : m ≤ L) :
      ∃ b q : ℤ, (-(3:ℤ)^m < 2*b ∧ 2*b < 3^m) ∧ (t:ℤ) = b + 3^m*q ∧
        wt ((3^k-s)*b) ≤ 16 := by
    obtain ⟨b,c,hb,hc⟩ := centered m x
    refine ⟨b,c+3^(L-m)*y,hb,?_,?_⟩
    · rw [e, hc, mul_add (3^m:ℤ), ← mul_assoc (3^m:ℤ), ← pow_add,
          Nat.add_sub_of_le hm]
      ring
    · rw [hc] at H
      exact (both_cuts k hk s hs m b c hb).1.trans H
  by_cases hk' : k < width a
  · have low : Window D0 (High a r t) := fun i hi => win i (by omega)
    exact (cert a ha k hk hk' s hs).excludes ha hr ht low
      (fun m _ hm => trunc m (hm.trans hD))
  have low : Window (width a) (High a r t) := fun i hi => win i (by omega)
  apply (rad a ha).excludes ha hr ht low
  intro m _ hm
  obtain ⟨b,q,hb,hq,hcost⟩ := trunc m (hm.trans hw)
  refine ⟨b,q,hb,hq,?_⟩
  have hle := pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) (show m ≤ k by omega)
  rw [double_block k s hs b (by omega)] at hcost
  omega

theorem local_products_on_exponent {R D0 L : ℕ} (rad : RadiusData)
    (cert : ShortData R D0) {a x y : ℤ} {r t : ℕ}
    (ha : Valid a) (hr : startAt a ≤ r) (ht : t%3 ≠ 0)
    (hb : -(3:ℤ)^r < 2*a ∧ 2*a < 3^r)
    (hD : D0 ≤ L) (hw : width a ≤ L) (win : Window L (High a r t))
    (e : (t:ℤ) = x+3^L*y) (k : ℕ) (hk : 0 < k)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    18 ≤ wt ((3^k-s)*(a+3^r*x)) :=
  (local_product rad cert ha hr ht hD hw win e k hk s hs).trans
    (both_cuts k hk s hs r a x hb).2

/-- x 可以是任意整数，只要与 n 的低 r+L 个三进制位相同。 -/
theorem simultaneous {R D0 L n : ℕ} (rad : RadiusData) (cert : ShortData R D0)
    (hD : D0 ≤ L) (hL : 79 ≤ L) (hn : 8 < n) (h4 : Initial (2^n) 4) :
    ∃ (a : ℤ) (r t : ℕ), Valid a ∧ startAt a ≤ r ∧ 0 < t ∧ t%3 ≠ 0 ∧
      (n:ℤ) = a + 3^r*(t:ℤ) ∧
      (Initial (2^n) (r+1+L) →
        ∀ x : ℤ, (n:ℤ) ≡ x [ZMOD 3^(r+L)] →
        ∀ k : ℕ, 0 < k → ∀ s : ℤ, s = 1 ∨ s = -1 →
        18 ≤ wt ((3^k-s)*x)) := by
  obtain ⟨he,a,r,t,ha,hr,hp,ht,eq,hb⟩ := decomposition_of_initial n hn h4
  refine ⟨a,r,t,ha,hr,hp,ht,eq,?_⟩
  intro init x hx k hk s hs
  obtain ⟨u,hu⟩ := hx.dvd
  have e : x = a+3^r*((t:ℤ)+3^L*u) := by
    rw [eq,pow_add] at hu
    linear_combination hu
  have hw : width a ≤ L := by
    unfold width
    split_ifs <;> omega
  rw [e]
  exact local_products_on_exponent (x := (t:ℤ)+3^L*u) (y := -u) rad cert ha hr ht hb
    hD hw (high_window_of_initial L he init eq) (by ring) k hk s hs

#print axioms local_product
#print axioms simultaneous

end Ternary406
