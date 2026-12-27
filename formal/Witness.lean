import Reduction

/-! # 可在内核内核对的第 203 位见证
不假设任何枚举表。使用重复平方和递归除三，避免展开巨大的 2^n。
-/

namespace Ternary406

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def binPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel+1, b, n, m =>
      let rest := binPow fuel ((b*b)%m) (n/2) m
      if n%2 = 0 then rest else (b*rest)%m

theorem binPow_ok (fuel b n m : ℕ) (hn : n < 2^fuel) :
    binPow fuel b n m = b^n % m := by
  induction fuel generalizing b n with
  | zero =>
    rw [pow_zero] at hn
    rw [binPow, show n = 0 by omega, pow_zero]
  | succ fuel ih =>
    rw [pow_succ] at hn
    have e := ih ((b*b)%m) (n/2) (by omega)
    have ee : (b*b)%m ≡ b*b [MOD m] := Nat.mod_mod _ _
    have E : binPow fuel ((b*b)%m) (n/2) m = b^(2*(n/2))%m := by
      rw [e, pow_mul, pow_two]
      exact ee.pow _
    simp only [binPow, E]
    split
    · rw [show 2*(n/2) = n by omega]
    · rw [Nat.mul_mod_mod, ← pow_succ', show 2*(n/2)+1 = n by omega]

def clearBelow : ℕ → ℕ → Bool
  | 0, _ => true
  | j+1, x => decide (x%3 < 2) && clearBelow j (x/3)

theorem clearBelow_ok (j x : ℕ) (h : clearBelow j x = true) :
    ∀ i : ℕ, i < j → x/3^i%3 < 2 := by
  induction j generalizing x with
  | zero => intro i hi; omega
  | succ j ih =>
    simp only [clearBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (x/3) h.2 i (by omega)

def FirstTwo (x j : ℕ) : Prop :=
  (∀ i : ℕ, i < j → x/3^i%3 < 2) ∧ x/3^j%3 = 2

theorem residue_first {x j y : ℕ} (e : x % 3^(j+1) = y)
    (hl : clearBelow j y = true) (hh : y/3^j%3 = 2) : FirstTwo x j := by
  have same (i : ℕ) (hi : i ≤ j) : x/3^i%3 = y/3^i%3 := by
    have hq : x % 3^(i+1) = y % 3^(i+1) := by
      rw [← e, Nat.mod_mod_of_dvd _ (pow_dvd_pow (3:ℕ) (by omega))]
    rw [pow_succ 3 i] at hq
    rw [← Nat.mod_mul_right_div_self, hq, Nat.mod_mul_right_div_self]
  exact ⟨fun i hi => (same i hi.le).symm ▸ clearBelow_ok j y hl i hi,
    (same j le_rfl).trans hh⟩

def wtFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, x => (if x%3 = 0 then 0 else 1) + wtFuel j ((x+1)/3)

theorem wtFuel_ok (j x : ℕ) (hx : 2*x < 3^j) : wt (x:ℤ) = wtFuel j x := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x = 0 by omega, wtFuel]
  | succ j ih =>
    rw [pow_succ] at hx
    have hp := Nat.mod_lt x (by decide : 0 < 3)
    have h : Odd ((3:ℕ)^j) := Odd.pow (show Odd (3:ℕ) from ⟨1, by decide⟩)
    obtain ⟨t,ht⟩ := h
    have hq := ih ((x+1)/3) (by omega)
    let q := (((x+1)/3:ℕ):ℤ)
    let d := (x:ℤ) - 3*q
    have h1 : -1 ≤ d ∧ d ≤ 1 := by dsimp [d,q]; omega
    have h2 : d.natAbs = if x%3 = 0 then 0 else 1 := by
      dsimp [d,q]; split <;> omega
    have h3 : (x:ℤ) = d + 3*q := by dsimp [d]; omega
    rw [h3, wt_digit _ _ h1, h2, wtFuel, ← hq]

def exampleN : ℕ :=
  40465254927268135877887592019892313804134557204565041210055011275067134776537799748923695620

private def exampleY : ℕ :=
  16865390708270149602154599845212517227933584830656970578883834634134226238729858159252741425262180

theorem witness : 8 < exampleN ∧ exampleN%2 = 0 ∧ exampleN % 3^40 = 0 ∧
    exampleN % 3^41 ≠ 0 ∧ wt exampleN = 18 ∧ FirstTwo (2^exampleN) 203 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [wtFuel_ok 193 exampleN (by decide +kernel)]
    decide +kernel
  · apply residue_first (y := exampleY)
    · rw [← binPow_ok 305 _ _ _ (by decide +kernel)]
      decide +kernel
    · decide +kernel
    · decide +kernel

#print axioms witness

end Ternary406
