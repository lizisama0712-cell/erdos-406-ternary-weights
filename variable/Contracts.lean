import VariableShift

/-! # 原始三进制数字的直接陈述
不用本项目的局部定义或任何外部计算表。
-/

theorem all_shifts (K : ℕ) :
    let E := {n : ℕ | ∃ p : ℕ, 0 < p ∧
      (let d := Nat.digits 3 (2^n)
       ((Finset.range (d.length+p)).filter (fun i =>
          ((List.replicate p 0 ++ d)[i]?).getD 0 ≠ (d[i]?).getD 0)).card) ≤ K}
    E.Finite ∧ E.ncard ≤
      (10 + 2*(5 + (2*(K+2))*(35 + Nat.clog 2 (2*(K+2)))) + 1) *
      (6724000000*(K+1)^21) := by
  have h := FreeShift.variable_shift K
  unfold FreeShift.levels Ternary.Weighted.start at h
  rw [ite_eq_right (by omega : 2*(K+2) ≠ 0)] at h
  exact h

#print axioms all_shifts

theorem best_shift_series :
    let delta := fun (p n : ℕ) =>
      let d := Nat.digits 3 (2^n)
      ((Finset.range (d.length+p)).filter (fun i =>
        ((List.replicate p 0 ++ d)[i]?).getD 0 ≠ (d[i]?).getD 0)).card
    ∃ D : ℕ → ℕ,
      (∀ n, 0 < D n ∧ (∃ p, 0 < p ∧ delta p n = D n) ∧
        (∀ p, 0 < p → D n ≤ delta p n)) ∧
      Summable (fun n : ℕ => 1 / (D n : ℝ)^21) := by
  exact ⟨FreeShift.optimum,
    fun n => ⟨FreeShift.optimum_pos n,FreeShift.optimum_spec n⟩,
    FreeShift.inverse_twenty_one⟩

theorem arbitrary_shifts (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) :
    Summable (fun n : ℕ =>
      let d := Nat.digits 3 (2^n)
      1 / ((((Finset.range (d.length+p n)).filter (fun i =>
          ((List.replicate (p n) 0 ++ d)[i]?).getD 0 ≠ (d[i]?).getD 0)).card : ℝ)^21)) := by
  apply Summable.of_nonneg_of_le _ _ FreeShift.inverse_twenty_one
  · intro n
    dsimp
    positivity
  · intro n
    change 1 / (FreeShift.distance (p n) n:ℝ)^21 ≤ 1 / (FreeShift.optimum n:ℝ)^21
    have h := FreeShift.optimum_pos n
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr ((FreeShift.optimum_spec n).2 (p n) (hp n))) _)

#print axioms best_shift_series
#print axioms arbitrary_shifts

/-! ## 不同步长的等差段

下列陈述只用等比和与整数。零系数或零长度允许补足到 h 段。
-/

theorem independent_progressions (h : ℕ) (hh : 1 ≤ h) :
    let E := {n : ℕ |
      ∃ (e s : ℕ → ℤ) (b p l : ℕ → ℕ),
        (∀ i < h, (e i).natAbs ≤ 1 ∧ (s i).natAbs ≤ 1 ∧ 0 < p i) ∧
        (2:ℤ)^n = ∑ i ∈ Finset.range h,
          e i*3^(b i)*(∑ j ∈ Finset.range (l i), (s i*3^(p i))^j)}
    E.Finite ∧ E.ncard ≤ 2^(12*h^2+50*h+20)*h^(12*h+10) :=
  Sparse406.progression_count hh

/-! ## 多重一次多项式

Cube ps 0 B 的系数只取 0、±1。其余条件显式写出，用不超过 K 项的带符号和表示。
-/

def sparse_case (d K : ℕ) (u : ℤ) (n : ℕ) : Prop :=
  ∃ B : ℤ, (¬3 ∣ B ∧ ∃ ps : List ℕ, ps.length ≤ d ∧
      (∀ p ∈ ps, 0 < p) ∧ Sparse406.Cube ps 0 B) ∧
      ∃ k ≤ K, ∃ (c : Fin k → ℤ) (e : Fin k → ℕ),
        (∀ i, (c i).natAbs ≤ 1) ∧ (∑ i, c i * 3^(e i)) = B*u*2^n

theorem sparse_iff (d K : ℕ) (u : ℤ) (n : ℕ) :
    sparse_case d K u n ↔ Sparse406.Hit d 0 K u n := by
  simp only [sparse_case,Sparse406.Hit,Sparse406.Allowed,Sparse406.Short,pow_zero]

theorem multilinear_count (d K J : ℕ) (hk : 1 ≤ K) (hj : K ≤ 2^J) (u : ℤ) (hu : u ≠ 0) :
    let E := {n | sparse_case d K u n}
    let a := (999:ℝ)/100
    E.Finite ∧ (E.ncard:ℝ) ≤ 820000*(K:ℝ)^a *
      (10076160000 * (2:ℝ)^d * ((40:ℝ)+d+J) * K * (K:ℝ)^a)^d := by
  simp only [sparse_iff]
  exact Sparse406.explicit_count hu hk hj d

theorem multilinear_inverse_moment (d : ℕ) :
    ∃ C : ℝ, ∀ (u : ℤ), u ≠ 0 → ∀ v : ℕ → ℕ, (∀ n, 0 < v n) →
      (∀ n, sparse_case d (v n) u n) →
      Summable (fun n : ℕ => 1/(v n:ℝ)^(10+11*d)) ∧
      (∑' n : ℕ, 1/(v n:ℝ)^(10+11*d)) ≤ C := by
  simp only [sparse_iff]
  exact Sparse406.uniform_moment d

#print axioms independent_progressions
#print axioms multilinear_count
#print axioms multilinear_inverse_moment
#print axioms Sparse406.product_count
#print axioms Sparse406.product_moment
