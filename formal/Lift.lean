import Weight
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.LinearCombination

/-! # 有限窗口与任意高位次之间的严格转换 -/

namespace Ternary406

def Scale (r : ℕ) : ℤ := 3^(r+1)
def U : ℕ → ℤ
  | 0 => -1
  | r+1 => U r + Scale r*((U r)^2 + 3^r*(U r)^3)

theorem lift_eq (r : ℕ) : (-2:ℤ)^(3^r) = 1 + Scale r * U r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ 3 r, pow_mul, ih, U]
    unfold Scale
    rw [pow_succ, pow_succ]
    ring

theorem stable_unit {m r : ℕ} (hr : m ≤ r+1) :
    U r ≡ U (m-1) [ZMOD 3^m] := by
  induction r with
  | zero => rw [show m-1 = 0 by omega]
  | succ r ih =>
    by_cases h : m ≤ r+1
    · refine Int.ModEq.trans ?_ (ih h)
      apply Int.ModEq.of_dvd (pow_dvd_pow (3:ℤ) h)
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-((U r)^2 + 3^r*(U r)^3), ?_⟩
      rw [U, Scale]
      ring
    · rw [show m-1 = r+1 by omega]

private theorem linear_power (d u : ℤ) (t : ℕ) :
    ∃ b : ℤ, (1+d*u)^t = 1+d*b ∧ b ≡ u*t [ZMOD d] := by
  induction t with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨v,hv,hc⟩ := ih
    refine ⟨v+u+d*v*u, ?_, ?_⟩
    · rw [pow_succ, hv]; ring
    obtain ⟨q,hq⟩ := hc.dvd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨q-v*u, ?_⟩
    rw [Int.natCast_succ]
    linear_combination hq

def Valid (a : ℤ) : Prop := a = 0 ∨ a = 2 ∨ a = 8 ∨ a = -1 ∨ a = -3

def Base (a : ℤ) : ℤ := -((-2:ℤ)^(a+3).toNat)
def Value (a : ℤ) (r t : ℕ) : ℤ := (-2:ℤ)^((a+3^r*(t:ℤ)).toNat)
def High (a : ℤ) (r t : ℕ) : ℤ := Value a r t / Scale r

theorem value_identity (a : ℤ) (r t : ℕ) (ha : Valid a) (hr : 2 ≤ r) (ht : 0 < t) :
    8 * Value a r t = Base a * ((-2:ℤ)^(3^r))^t := by
  have h3 : (9:ℤ) ≤ 3^r := by simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) hr
  have ha' : -3 ≤ a := by unfold Valid at ha; omega
  have hat : 0 ≤ a+3^r*(t:ℤ) := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ (t:ℤ) by omega)
      (show (0:ℤ) ≤ 3^r by omega)
    omega
  have e : (a+3^r*(t:ℤ)).toNat + 3 = (a+3).toNat+3^r*t := by
    have h1 := Int.toNat_of_nonneg hat
    have h2 := Int.toNat_of_nonneg (show 0 ≤ a+3 by omega)
    have eq : ((3^r*t : ℕ) : ℤ) = 3^r*(t:ℤ) := by push_cast; rfl
    omega
  unfold Base Value
  rw [← pow_mul, neg_mul, ← pow_add, ← e, pow_add]
  ring

theorem value_linear (a : ℤ) (r t m : ℕ) (ha : Valid a)
    (hr : 2 ≤ r) (ht : 0 < t) (hm : m ≤ r+1) :
    ∃ b : ℤ, 8 * Value a r t = Base a + Scale r*b ∧
      b ≡ Base a*(U (m-1)*t) [ZMOD 3^m] := by
  obtain ⟨z,hz,hc⟩ := linear_power (Scale r) (U r) t
  refine ⟨Base a*z, ?_, ?_⟩
  · rw [value_identity a r t ha hr ht, lift_eq, hz]
    ring
  have h0 := Int.ModEq.of_dvd (pow_dvd_pow (3:ℤ) hm) hc
  exact (h0.trans ((stable_unit hm).mul_right (t:ℤ))).mul_left _

theorem cancel_two {m : ℕ} {x y : ℤ} (h : 2*x ≡ 2*y [ZMOD 3^m]) :
    x ≡ y [ZMOD 3^m] := by
  obtain ⟨u,hu⟩ := h.dvd
  obtain ⟨v,hv⟩ := pow_odd m
  refine Int.modEq_iff_dvd.mpr ⟨y-x-v*u, ?_⟩
  calc
    _ = 3^m*(y-x)-v*(3^m*u) := by rw [← hu, hv]; ring
    _ = _ := by ring

theorem cancel_eight {m : ℕ} {x y : ℤ} (h : 8*x ≡ 8*y [ZMOD 3^m]) :
    x ≡ y [ZMOD 3^m] := by
  apply cancel_two
  apply cancel_two
  apply cancel_two
  convert h using 1 <;> ring

/-- 统一以 8 清除中心值中的分母，避免处理负有理指数。 -/
private theorem carry_interval {d x A b : ℤ} (hd : 2048 < d)
    (hA : -4 ≤ A ∧ A ≤ 2048) (he : 8*x = A+d*b) :
    let v := b-8*(x/d)
    (0 ≤ A → 0 ≤ v ∧ v < 8) ∧ (A < 0 → 0 < v ∧ v ≤ 8) := by
  let v := b-8*(x/d)
  have hm := Int.emod_add_mul_ediv x d
  have eq : 8*(x%d) = A+d*v := by
    dsimp [v]
    linear_combination he + 8*hm
  have lo := Int.emod_nonneg x (show d ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x (show 0 < d by omega)
  change (0 ≤ A → 0 ≤ v ∧ v < 8) ∧ (A < 0 → 0 < v ∧ v ≤ 8)
  constructor
  · intro h
    constructor
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) (show 0 ≤ d by omega)
      nlinarith
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (show 8 ≤ v by omega) (show 0 ≤ d by omega)
      nlinarith
  · intro h
    constructor
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (show v ≤ 0 by omega) (show 0 ≤ d by omega)
      nlinarith
    · by_contra hh
      have := mul_le_mul_of_nonneg_left (show 9 ≤ v by omega) (show 0 ≤ d by omega)
      nlinarith

private theorem scale_mod (r : ℕ) : Scale r ≡ 3^(r%2+1) [ZMOD 8] := by
  have hx := Int.ModEq.pow (r/2) (show (3:ℤ)^2 ≡ 1 [ZMOD 8] by decide)
  have e : r+1 = r%2+1+2*(r/2) := by omega
  unfold Scale
  rw [e, pow_add, pow_mul]
  simpa using hx.mul_left ((3:ℤ)^(r%2+1))

private theorem carry_mod {x A r b} (e : 8*x = A+Scale r*b) :
    b-8*(x / Scale r) ≡ -Scale r*A [ZMOD 8] := by
  have h : Scale r*b ≡ -A [ZMOD 8] := by
    refine Int.modEq_iff_dvd.mpr ⟨-x, ?_⟩
    linear_combination e
  have h2 : Scale r*Scale r ≡ 1 [ZMOD 8] := by
    have z := Int.ModEq.pow (r+1) (show (3:ℤ)^2 ≡ 1 [ZMOD 8] by decide)
    rw [← pow_two, Scale, ← pow_mul, mul_comm (r+1), pow_mul]
    simpa using z
  have z := h.mul_left (Scale r)
  rw [← mul_assoc, mul_neg, ← neg_mul] at z
  have z' := ((h2.mul_right b).symm.trans z)
  rw [one_mul] at z'
  refine Int.ModEq.trans ?_ z'
  exact Int.modEq_iff_dvd.mpr ⟨x / Scale r, by ring⟩

/-- 对同奇偶的两个赋值，归一化高位窗口完全相同。 -/
theorem stable_high (a : ℤ) (r j t m : ℕ) (ha : Valid a) (ht : 0 < t)
    (hr : 6 ≤ r) (hj : 6 ≤ j) (he : r%2 = j%2) (h1 : m ≤ r+1) (h2 : m ≤ j+1) :
    High a r t ≡ High a j t [ZMOD 3^m] := by
  obtain ⟨b,eb,cb⟩ := value_linear a r t m ha (by omega) ht h1
  obtain ⟨c,ec,cc⟩ := value_linear a j t m ha (by omega) ht h2
  have hb : -4 ≤ Base a ∧ Base a ≤ 2048 := by
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  have scale_gt (i : ℕ) (hi : 6 ≤ i) : 2048 < Scale i := by
    have hz := pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) (show 7 ≤ i+1 by omega)
    unfold Scale
    norm_num at hz
    omega
  have hbr := carry_interval (scale_gt r hr) hb eb
  have hcj := carry_interval (scale_gt j hj) hb ec
  have z : Scale r ≡ Scale j [ZMOD 8] := by
    have z' := scale_mod r
    rw [he] at z'
    exact z'.trans (scale_mod j).symm
  have u := ((carry_mod eb).trans (z.neg.mul_right (Base a))).trans (carry_mod ec).symm
  change (b-8*High a r t)%8 = (c-8*High a j t)%8 at u
  have hh : b-8*High a r t = c-8*High a j t := by
    unfold High at *
    dsimp only at hbr hcj
    by_cases h : 0 ≤ Base a <;> omega
  apply cancel_eight
  obtain ⟨l,hl⟩ := (cb.trans cc.symm).dvd
  exact Int.modEq_iff_dvd.mpr ⟨l, by omega⟩

#print axioms stable_high

def Window (m : ℕ) (z : ℤ) : Prop :=
  ∀ i : ℕ, i < m → z % (3^(i+1)) < 2*3^i

theorem window_move {m : ℕ} {z y : ℤ} (hz : Window m z)
    (h : z ≡ y [ZMOD 3^m]) : Window m y := by
  intro i hi
  have eq : z % (3^(i+1)) = y % (3^(i+1)) :=
    Int.ModEq.of_dvd (pow_dvd_pow (3:ℤ) hi) h
  rw [← eq]
  exact hz i hi

theorem quotient_congr {d x y q : ℤ} (hd : d ≠ 0) (h : x ≡ y [ZMOD d*q]) :
    x/d ≡ y/d [ZMOD q] := by
  have hm : x%d = y%d := Int.ModEq.of_dvd (dvd_mul_right d q) h
  have he : y-x = d*(y/d-x/d) := by
    linear_combination Int.emod_add_mul_ediv x d - Int.emod_add_mul_ediv y d - hm
  obtain ⟨z,hz⟩ := h.dvd
  rw [he, mul_assoc] at hz
  exact Int.modEq_iff_dvd.mpr ⟨z, mul_left_cancel₀ hd hz⟩

/-- 低 m 个输入位确定归一化输出的低 m 位。 -/
theorem reduce_high (a : ℤ) (r t m : ℕ) (ha : Valid a) (hr : 2 ≤ r)
    (ht : 0 < t%3^m) : High a r t ≡ High a r (t%3^m) [ZMOD 3^m] := by
  let v := t%3^m
  have hv : 0 < v := ht
  have ha' : -3 ≤ a := by unfold Valid at ha; omega
  have h3 : (9:ℤ) ≤ 3^r := by simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) hr
  have hp : 0 ≤ a+3^r*(v:ℤ) := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ (v:ℤ) by omega)
      (show (0:ℤ) ≤ 3^r by omega)
    omega
  let k := 3^(r+m)*(t/3^m)
  have he : a+3^r*(t:ℤ) = a+3^r*(v:ℤ)+(k:ℤ) := by
    have hf : (v:ℤ)+3^m*((t/3^m:ℕ):ℤ) = (t:ℤ) := by
      exact_mod_cast Nat.mod_add_div t (3^m)
    dsimp only [k]
    push_cast at hf ⊢
    rw [pow_add]
    linear_combination -((3:ℤ)^r)*hf
  have ee : (a+3^r*(t:ℤ)).toNat = (a+3^r*(v:ℤ)).toNat + k := by omega
  unfold High
  apply quotient_congr (show Scale r ≠ 0 from pow_ne_zero _ (by decide))
  have hl : (-2:ℤ)^(3^(r+m)) ≡ 1 [ZMOD Scale r * 3^m] := by
    rw [lift_eq]
    have hd : Scale (r+m) = Scale r * 3^m := by
      unfold Scale
      rw [← pow_add, show r+m+1=r+1+m by omega]
    rw [hd]
    exact Int.modEq_iff_dvd.mpr ⟨-U (r+m), by ring⟩
  change Value a r t ≡ Value a r v [ZMOD Scale r * 3^m]
  unfold Value
  rw [ee, pow_add]
  have hpow : (-2:ℤ)^k ≡ 1 [ZMOD Scale r * 3^m] := by
    dsimp [k]
    rw [pow_mul]
    simpa using hl.pow (t/3^m)
  simpa using hpow.mul_left ((-2:ℤ)^((a+3^r*(v:ℤ)).toNat))

def Clean (x : ℕ) : Prop := Nat.digits 3 x ⊆ [0,1]

theorem clean_digit (x i : ℕ) (hx : Clean x) : (x/3^i)%3 < 2 := by
  induction i generalizing x with
  | zero =>
    by_cases h : x = 0
    · simp [h]
    unfold Clean at hx
    rw [Nat.digits_eq_cons_digits_div (by decide) h] at hx
    have hmem : x%3 ∈ ([0,1] : List ℕ) := hx (List.mem_cons_self)
    simp at hmem
    simp only [pow_zero, Nat.div_one]
    omega
  | succ i ih =>
    by_cases h : x = 0
    · simp [h]
    unfold Clean at hx
    rw [Nat.digits_eq_cons_digits_div (by decide) h] at hx
    have hh : Clean (x/3) := fun _ hu => hx (List.mem_cons_of_mem _ hu)
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih (x/3) hh

def Initial (x m : ℕ) : Prop := ∀ i : ℕ, i < m → (x/3^i)%3 < 2

theorem high_window_of_initial {n : ℕ} {a : ℤ} {r t : ℕ} (m : ℕ) (he : Even n)
    (hn : Initial (2^n) (r+1+m)) (eq : (n:ℤ) = a+3^r*(t:ℤ)) :
    Window m (High a r t) := by
  have hv : High a r t = ((2^n / 3^(r+1) : ℕ) : ℤ) := by
    unfold High Value Scale
    rw [← eq, Int.toNat_natCast, he.neg_pow]
    push_cast
    rfl
  rw [hv]
  intro i _
  have hb : ((2^n / 3^(r+1)) % 3^(i+1) : ℕ) < 2*3^i := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^i)).mp
    rw [pow_succ 3 i, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]
    exact hn (r+1+i) (by omega)
  exact_mod_cast hb

theorem high_window {n : ℕ} {a : ℤ} {r t : ℕ} (m : ℕ) (he : Even n)
    (hn : Clean (2^n)) (eq : (n:ℤ) = a+3^r*(t:ℤ)) :
    Window m (High a r t) :=
  high_window_of_initial m he (fun i _ => clean_digit (2^n) i hn) eq

#print axioms reduce_high
#print axioms high_window

end Ternary406
