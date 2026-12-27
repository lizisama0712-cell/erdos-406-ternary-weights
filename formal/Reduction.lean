import Lift

/-! # 把第 406 题的两个局部限制化到明确的有限检查
只把计算上界作为定理前提。文件不引入额外公理，也不把前提说成已通过内核验证。
-/

namespace Ternary406

def startAt (a : ℤ) : ℕ := if a = 8 ∨ a = -1 then 3 else 2

private theorem lowTest (n : ℕ) (h : Initial (2^n) 4) :
    n%2 = 0 ∧ (n%9 = 0 ∨ n%9 = 2 ∨ n%27 = 8 ∨ n%27 = 26 ∨ n%9 = 6) := by
  have table : ∀ z : Fin 54,
      2^z.val%3 < 2 → (2^z.val/3)%3 < 2 → (2^z.val/9)%3 < 2 →
      (2^z.val/27)%3 < 2 →
      z.val%2 = 0 ∧ (z.val%9 = 0 ∨ z.val%9 = 2 ∨ z.val%27 = 8 ∨
      z.val%27 = 26 ∨ z.val%9 = 6) := by decide +kernel
  have he : 2^n % 81 = 2^(n%54) % 81 := by
    have h54 : (2:ℕ)^54 ≡ 1 [MOD 81] := by decide
    have h1 := ((h54.pow (n/54)).mul_left (2^(n%54)))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at h1
    exact h1
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  norm_num only [pow_zero,pow_one,Nat.div_one, show (3:ℕ)^2 = 9 by decide,
    show (3:ℕ)^3 = 27 by decide] at h0 h1 h2 h3
  have hh := table ⟨n%54, Nat.mod_lt _ (by decide)⟩
  simp only at hh
  omega

private theorem strip (m : ℕ) (hm : 0 < m) :
    ∃ r t : ℕ, 0 < t ∧ t%3 ≠ 0 ∧ m = 3^r*t := by
  by_cases h : m%3 = 0
  · have hm' : 0 < m/3 := by omega
    obtain ⟨r,t,ht,h3,he⟩ := strip (m/3) hm'
    refine ⟨r+1,t,ht,h3,?_⟩
    rw [pow_succ', mul_assoc, ← he]
    omega
  exact ⟨0,m,hm,h,by simp⟩
termination_by m
decreasing_by omega

theorem decomposition_of_initial (n : ℕ) (hn : 8 < n) (h : Initial (2^n) 4) :
    Even n ∧ ∃ (a : ℤ) (r t : ℕ), Valid a ∧ startAt a ≤ r ∧
      0 < t ∧ t%3 ≠ 0 ∧ (n:ℤ) = a + 3^r*(t:ℤ) ∧
      (-(3:ℤ)^r < 2*a ∧ 2*a < 3^r) := by
  obtain ⟨he, hc⟩ := lowTest n h
  refine ⟨Nat.even_iff.mpr he, ?_⟩
  have hbase : ∃ a : ℤ, Valid a ∧ (3:ℤ)^(startAt a) ∣ (n:ℤ)-a := by
    rcases hc with h0 | h2 | h8 | h1 | h3
    · exact ⟨0, by unfold Valid; omega, show (9:ℤ) ∣ (n:ℤ)-0 by omega⟩
    · exact ⟨2, by unfold Valid; omega, show (9:ℤ) ∣ (n:ℤ)-2 by omega⟩
    · exact ⟨8, by unfold Valid; omega, show (27:ℤ) ∣ (n:ℤ)-8 by omega⟩
    · exact ⟨-1, by unfold Valid; omega, show (27:ℤ) ∣ (n:ℤ)-(-1) by omega⟩
    · exact ⟨-3, by unfold Valid; omega, show (9:ℤ) ∣ (n:ℤ)-(-3) by omega⟩
  obtain ⟨a,ha,d,hd⟩ := hbase
  have ha' : a ≤ 8 := by unfold Valid at ha; omega
  have hp : 0 < (3:ℤ)^(startAt a) := by positivity
  have hd' : 0 < d := by
    by_contra hh
    have := mul_nonpos_of_nonneg_of_nonpos hp.le (show d ≤ 0 by omega)
    omega
  obtain ⟨j,t,ht,h3,hj⟩ := strip d.toNat (by omega)
  have hdt : d = 3^j*(t:ℤ) := by
    have h' : (d.toNat:ℤ) = 3^j*(t:ℤ) := by exact_mod_cast hj
    omega
  have hmin : (-(3:ℤ)^(startAt a) < 2*a ∧ 2*a < 3^(startAt a)) := by
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  have hle := pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) (Nat.le_add_right (startAt a) j)
  refine ⟨a,startAt a+j,t,ha,by omega,ht,h3,?_,by omega⟩
  rw [pow_add, mul_assoc, ← hdt]
  omega

theorem decomposition (n : ℕ) (hn : 8 < n) (h : Clean (2^n)) :
    Even n ∧ ∃ (a : ℤ) (r t : ℕ), Valid a ∧ startAt a ≤ r ∧
      0 < t ∧ t%3 ≠ 0 ∧ (n:ℤ) = a + 3^r*(t:ℤ) ∧
      (-(3:ℤ)^r < 2*a ∧ 2*a < 3^r) :=
  decomposition_of_initial n hn (fun i _ => clean_digit (2^n) i h)

#print axioms decomposition

/-- 有限前提。t 只在一个周期内，v 是它的居中代表。 -/
def CaseCheck (a : ℤ) (r m : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ t : ℕ, 0 < t → t < 3^m → t%3 ≠ 0 →
    ∀ v : ℤ, (-(3:ℤ)^m < 2*v ∧ 2*v < 3^m) →
    (t:ℤ) ≡ v [ZMOD 3^m] → P v → ¬ Window m (High a r t)

/-- 对五个中心之一的计算报告。R 是较小的奇偶代表，L 为窗口长度。 -/
def Report (a : ℤ) (R L : ℕ) (P : ℤ → Prop) : Prop :=
  ∃ u : ℕ, 6 ≤ u ∧ u ≤ R ∧ u < L ∧
    (∀ r : ℕ, startAt a ≤ r → r < u → CaseCheck a r L P) ∧
    (∀ j : ℕ, R ≤ j → j ≤ R+1 → CaseCheck a j (u+1) P)

private theorem trunc_test {a : ℤ} {r m t : ℕ} {P : ℤ → Prop}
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

/-- 仅用报告中的有限前提排除所有位次。 -/
theorem Report.excludes {a : ℤ} {r t R L : ℕ} {P : ℤ → Prop}
    (rep : Report a R L P) (ha : Valid a) (hr : startAt a ≤ r) (ht : t%3 ≠ 0)
    (win : Window L (High a r t))
    (small : ∀ m : ℕ, 0 < m → m ≤ L →
      ∃ v q : ℤ, (-(3:ℤ)^m < 2*v ∧ 2*v < 3^m) ∧ (t:ℤ) = v + 3^m*q ∧ P v) :
    False := by
  obtain ⟨u,hu,hR,hL,lower,upper⟩ := rep
  have h2 : 2 ≤ r := by unfold startAt at hr; split at hr <;> omega
  by_cases h : r < u
  · exact trunc_test ha h2 ht (by omega) (lower _ hr h) win (small L (by omega) le_rfl)
  let j := if r%2 = R%2 then R else R+1
  have hj : R ≤ j ∧ j ≤ R+1 ∧ r%2 = j%2 := by unfold j; split <;> omega
  have win' : Window (u+1) (High a r t) := fun i hi => win i (by omega)
  have eq := stable_high a r j t (u+1) ha (by omega) (by omega) (by omega) hj.2.2
    (by omega) (by omega)
  exact trunc_test ha (by omega) ht (by omega) (upper j hj.1 hj.2.1)
    (window_move win' eq) (small (u+1) (by omega) (by omega))

theorem wt_parity (x : ℤ) : (wt x : ℤ)%2 = x%2 := by
  by_cases hx : x = 0
  · simp [hx]
  let q := (x+1)/3
  let d := x-3*q
  have hd : -1 ≤ d ∧ d ≤ 1 := by dsimp [d,q]; omega
  have e : x = d+3*q := by dsimp [d]; omega
  have hw := (congrArg wt e).trans (wt_digit _ _ hd)
  have ih := wt_parity q
  omega
termination_by x.natAbs
decreasing_by omega

def DirectData (L : ℕ) : Prop :=
  ∀ a : ℤ, Valid a → Report a 216 L (fun v => wt a + wt v ≤ 18)

theorem direct_result {L n : ℕ} (cert : DirectData L)
    (hn : 8 < n) (h : Clean (2^n)) : 20 ≤ wt n := by
  obtain ⟨he,a,r,t,ha,hr,_,ht,eq,hb⟩ := decomposition n hn h
  by_contra hwt
  have par := wt_parity n
  have even := Nat.even_iff.mp he
  have hw : wt (n:ℤ) ≤ 18 := by omega
  rw [eq, wt_split r a (t:ℤ) hb] at hw
  apply (cert a ha).excludes ha hr ht (high_window L he h eq)
  intro m _ _
  obtain ⟨v,q,hv,eq'⟩ := centered m t
  refine ⟨v,q,hv,eq',?_⟩
  rw [eq', wt_split m v q hv] at hw
  omega

#print axioms Report.excludes
#print axioms direct_result

/-- 八位预算的拒绝窗口长度，按 a=0,2,8,-1,-3 的次序。 -/
def width (a : ℤ) : ℕ :=
  if a = 0 then 62 else if a = 2 then 64 else if a = 8 then 69
  else if a = -1 then 79 else 61

def RadiusData : Prop :=
  ∀ a : ℤ, Valid a → Report a 216 (width a) (fun v => wt v ≤ 8)

def FoldData : Prop :=
  ∀ a : ℤ, Valid a → ∀ k : ℕ, 0 < k → k < width a →
    ∀ s : ℤ, s = 1 ∨ s = -1 →
      Report a 200 200 (fun v => wt ((3^k-s)*v) ≤ 16)

/-- 两组有限检查蕴含对所有步长 k 的结论。 -/
theorem folded_tail (rad : RadiusData) (fold : FoldData)
    {a : ℤ} {r t : ℕ} (ha : Valid a) (hr : startAt a ≤ r) (ht : t%3 ≠ 0)
    (good : ∀ L : ℕ, Window L (High a r t))
    (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    18 ≤ wt ((3^k-s)*(t:ℤ)) := by
  by_contra hx
  have hp : Even ((3:ℤ)^k-s) := by
    obtain ⟨j,he⟩ := pow_odd k
    rw [Int.even_iff]; omega
  have hw : wt ((3^k-s)*(t:ℤ)) ≤ 16 := by
    have h0 := wt_parity ((3^k-s)*(t:ℤ))
    have h1 := Int.even_iff.mp (hp.mul_right (t:ℤ))
    omega
  by_cases hu : k < width a
  · apply (fold a ha k hk hu s hs).excludes ha hr ht (good 200)
    intro m _ _
    obtain ⟨v,q,hv,eq⟩ := centered m t
    refine ⟨v,q,hv,eq,?_⟩
    rw [eq] at hw
    exact (both_cuts k hk s hs m v q hv).1.trans hw
  · apply (rad a ha).excludes ha hr ht (good (width a))
    intro m _ hm
    obtain ⟨v,q,hv,eq⟩ := centered m t
    refine ⟨v,q,hv,eq,?_⟩
    rw [eq] at hw
    have hh := (both_cuts k hk s hs m v q hv).1.trans hw
    have hle := pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) (show m ≤ k by omega)
    rw [double_block k s hs v (by omega)] at hh
    omega

theorem folded_result (rad : RadiusData) (fold : FoldData)
    {n : ℕ} (hn : 8 < n) (h : Clean (2^n))
    (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    18 ≤ wt ((3^k-s)*(n:ℤ)) := by
  obtain ⟨he,a,r,t,ha,hr,_,ht,eq,hb⟩ := decomposition n hn h
  have hw := folded_tail rad fold ha hr ht (fun L => high_window L he h eq) k hk s hs
  rw [eq]
  exact hw.trans (both_cuts k hk s hs r a t hb).2

theorem no_eight_segments (rad : RadiusData) (fold : FoldData)
    {n : ℕ} (hn : 8 < n) (h : Clean (2^n))
    (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s = 1 ∨ s = -1)
    {j : ℕ} (rep : Segments k s j n) : 9 ≤ j := by
  have h1 := segments_bound k s hs rep
  have h2 := folded_result rad fold hn h k hk s hs
  omega

#print axioms folded_result
#print axioms no_eight_segments

end Ternary406
