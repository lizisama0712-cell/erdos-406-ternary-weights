import Ternary406

/-! # 声明审计
所有有限搜索均保留前提。见证结论没有计算表前提。
-/
namespace Check406
open Ternary406

theorem exponent (n : ℕ) (data : DirectData 163) (hn : 8 < n)
    (ok : Nat.digits 3 (2^n) ⊆ [0,1]) : 20 ≤ wt n :=
  direct_result data hn ok

theorem local_exponent (n : ℕ) (data : DirectData 163) (hn : 8 < n)
    (ok : ∀ i : ℕ, i < 4 → 2^n/3^i%3 < 2) :
    Even n ∧ ∃ (a : ℤ) (r t : ℕ), Valid a ∧ startAt a ≤ r ∧
      0 < t ∧ t%3 ≠ 0 ∧ (n:ℤ) = a + 3^r*(t:ℤ) ∧
      ((∀ i : ℕ, i < r+1+163 → 2^n/3^i%3 < 2) →
        ∀ x : ℤ, (n:ℤ) ≡ x [ZMOD 3^(r+163)] → 19 ≤ wt x) :=
  local_full (original_budget data) hn ok

def RangeData (R D0 : ℕ) : Prop :=
  ∀ a : ℤ, Valid a → ∀ k : ℕ, 4 ≤ k → k < width a →
    ∀ s : ℤ, s = 1 ∨ s = -1 →
      Report a R D0 (fun v => wt ((3^k-s)*v) ≤ 16)

theorem covered_product {R D0 L : ℕ} (rad : RadiusData) (cert : RangeData R D0)
    {a x y : ℤ} {r t : ℕ} (ha : Valid a) (hr : startAt a ≤ r) (ht : t%3 ≠ 0)
    (hD : D0 ≤ L) (hw : width a ≤ L) (win : Window L (High a r t))
    (e : (t:ℤ) = x+3^L*y) (k : ℕ) (hk : 4 ≤ k)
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
      exact (both_cuts k (by omega) s hs m b c hb).1.trans H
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

theorem covered_products_on_exponent {R D0 L : ℕ} (rad : RadiusData)
    (cert : RangeData R D0) {a x y : ℤ} {r t : ℕ}
    (ha : Valid a) (hr : startAt a ≤ r) (ht : t%3 ≠ 0)
    (hb : -(3:ℤ)^r < 2*a ∧ 2*a < 3^r)
    (hD : D0 ≤ L) (hw : width a ≤ L) (win : Window L (High a r t))
    (e : (t:ℤ) = x+3^L*y) (k : ℕ) (hk : 4 ≤ k)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    18 ≤ wt ((3^k-s)*(a+3^r*x)) :=
  (covered_product rad cert ha hr ht hD hw win e k hk s hs).trans
    (both_cuts k (by omega) s hs r a x hb).2

/-- x 可以是任意整数，只要与 n 的低 r+L 个三进制位相同。 -/
theorem covered_simultaneous {R D0 L n : ℕ} (rad : RadiusData) (cert : RangeData R D0)
    (hD : D0 ≤ L) (hL : 79 ≤ L) (hn : 8 < n) (h4 : Initial (2^n) 4) :
    ∃ (a : ℤ) (r t : ℕ), Valid a ∧ startAt a ≤ r ∧ 0 < t ∧ t%3 ≠ 0 ∧
      (n:ℤ) = a + 3^r*(t:ℤ) ∧
      (Initial (2^n) (r+1+L) →
        ∀ x : ℤ, (n:ℤ) ≡ x [ZMOD 3^(r+L)] →
        ∀ k : ℕ, 4 ≤ k → ∀ s : ℤ, s = 1 ∨ s = -1 →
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
  exact covered_products_on_exponent (x := (t:ℤ)+3^L*u) (y := -u) rad cert ha hr ht hb
    hD hw (high_window_of_initial L he init eq) (by ring) k hk s hs

theorem segment (n : ℕ) (rad : RadiusData) (data : RangeData 216 148) (hn : 8 < n)
    (ok : Nat.digits 3 (2^n) ⊆ [0,1]) (k : ℕ) (hk : 4 ≤ k) (s : ℤ)
    (hs : s = 1 ∨ s = -1) : 18 ≤ wt ((3^k-s)*(n:ℤ)) ∧
      ∀ (j : ℕ), Segments k s j n → 9 ≤ j := by
  have good (L : ℕ) : Initial (2^n) L := fun i _ => clean_digit (2^n) i ok
  obtain ⟨a,r,t,_,_,_,_,_,test⟩ :=
    covered_simultaneous (L := 148) rad data le_rfl (by decide) hn (good 4)
  have bound := test (good _) n (Int.ModEq.refl _) k hk s hs
  refine ⟨bound,?_⟩
  intro j rep
  have h := segments_bound k s hs rep
  omega

private theorem single_test {a : ℤ} {r m t : ℕ} {P : ℤ → Prop}
    (ha : Valid a) (hr : 2 ≤ r) (ht : t%3 ≠ 0) (hm : 0 < m)
    (test : CaseCheck a r m P) (win : Window m (High a r t))
    (small : ∃ v q : ℤ, (-(3:ℤ)^m < 2*v ∧ 2*v < 3^m) ∧
      (t:ℤ) = v + 3^m*q ∧ P v) : False := by
  obtain ⟨v,q,hv,eq,hsmall⟩ := small
  have hd : (3:ℕ) ∣ 3^m := by simpa using pow_dvd_pow (3:ℕ) hm
  have htu : t%3^m%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ hd]; exact ht
  have tp : 0 < t%3^m := by omega
  have he : (↑(t%3^m):ℤ) ≡ (t:ℤ) [ZMOD 3^m] := by
    rw [show (3:ℤ)^m = (↑((3:ℕ)^m):ℤ) by push_cast; rfl]
    apply Int.natCast_modEq_iff.mpr
    show (t%3^m)%3^m = t%3^m
    exact Nat.mod_mod _ _
  have hq : (t:ℤ) ≡ v [ZMOD 3^m] := by
    refine Int.modEq_iff_dvd.mpr ⟨-q, ?_⟩
    rw [eq]; ring
  exact test _ tp (Nat.mod_lt _ (by positivity)) htu v hv (he.trans hq) hsmall
    (window_move win (reduce_high a r t m ha hr tp))

/-- 表 stable20.csv 的两个稳定代表。初始窗口位置与中心有关。 -/
def threshold (a : ℤ) : ℕ :=
  if a = 0 then 169 else if a = 2 then 142 else if a = 8 then 143
  else if a = -1 then 162 else 155

def StableTwenty : Prop :=
  ∀ a : ℤ, Valid a → ∀ j : ℕ, 216 ≤ j → j ≤ 217 →
    CaseCheck a j (threshold a + 1) (fun v => wt a + wt v ≤ 20)

theorem stable_exponent (n : ℕ) (data : StableTwenty) (hn : 8 < n)
    (ok : Nat.digits 3 (2^n) ⊆ [0,1]) :
    ∃ (a : ℤ) (r t : ℕ), Valid a ∧ startAt a ≤ r ∧
      0 < t ∧ t%3 ≠ 0 ∧ (n:ℤ) = a + 3^r*(t:ℤ) ∧
      (threshold a ≤ r → 22 ≤ wt n) := by
  obtain ⟨he,a,r,t,ha,hr,hp,ht,eq,hb⟩ := decomposition n hn ok
  refine ⟨a,r,t,ha,hr,hp,ht,eq,?_⟩
  intro big
  by_contra small
  have par := wt_parity n
  have even := Nat.even_iff.mp he
  have hw : wt (n:ℤ) ≤ 20 := by omega
  rw [eq, wt_split r a (t:ℤ) hb] at hw
  let j : ℕ := 216 + r%2
  have low : 6 ≤ threshold a := by unfold threshold; split_ifs <;> omega
  have top : threshold a ≤ 169 := by unfold threshold; split_ifs <;> omega
  have hj : 216 ≤ j ∧ j ≤ 217 ∧ r%2 = j%2 := by dsimp [j]; omega
  have win := high_window (threshold a+1) he ok eq
  have win' := window_move win
    (stable_high a r j t (threshold a+1) ha hp (by omega) (by omega)
      hj.2.2 (by omega) (by omega))
  apply single_test ha (by omega) ht (by omega)
    (data a ha j hj.1 hj.2.1) win'
  obtain ⟨b,q,hb,eb⟩ := centered (threshold a+1) t
  refine ⟨b,q,hb,eb,?_⟩
  rw [eb, wt_split _ _ _ hb] at hw
  omega

set_option maxRecDepth 8000 in
theorem fixed_example :
    let n : ℕ := 40465254927268135877887592019892313804134557204565041210055011275067134776537799748923695620
    8 < n ∧ n%2 = 0 ∧ n % 3^40 = 0 ∧ n % 3^41 ≠ 0 ∧ wt n = 18 ∧
      (∀ i : ℕ, i < 203 → 2^n/3^i%3 < 2) ∧ 2^n/3^203%3 = 2 :=
  by
    have h := witness
    unfold FirstTwo exampleN at h
    exact h

#print axioms exponent
#print axioms local_exponent
#print axioms segment
#print axioms covered_simultaneous
#print axioms stable_exponent
#print axioms fixed_example

end Check406
