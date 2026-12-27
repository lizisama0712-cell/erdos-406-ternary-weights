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
