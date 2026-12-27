import Cube

/-! # 有界系数的带符号 3 幂和，允许重复幂次 -/
namespace Sparse406
open Finset Ternary.Signed

def Short (W K : ℕ) (x : ℤ) : Prop :=
  ∃ k ≤ K, ∃ (c : Fin k → ℤ) (e : Fin k → ℕ),
    (∀ i, (c i).natAbs ≤ 3^W) ∧ (∑ i, c i * 3^(e i)) = x

variable {W V K N p : ℕ} {x y : ℤ} {ps : List ℕ}

theorem Short.zero (W K : ℕ) : Short W K 0 :=
  ⟨0,Nat.zero_le _,fun _ => 0,fun _ => 0,by simp,by simp⟩

theorem Short.one (hx : x.natAbs ≤ 3^W) (p : ℕ) : Short W 1 (x*3^p) :=
  ⟨1,le_rfl,fun _ => x,fun _ => p,fun _ => hx,by simp⟩

theorem Short.mono (hx : Short W K x) (hK : K ≤ N) : Short W N x := by
  obtain ⟨k,hk,h⟩ := hx
  exact ⟨k,hk.trans hK,h⟩

theorem Short.add (hx : Short W K x) (hy : Short W N y) : Short W (K+N) (x+y) := by
  obtain ⟨k,hk,c,e,hc,rfl⟩ := hx
  obtain ⟨n,hn,d,f,hd,rfl⟩ := hy
  refine ⟨k+n,by omega,Fin.append c d,Fin.append e f,?_,?_⟩
  · intro i
    refine Fin.addCases (m:=k) (n:=n) ?_ ?_ i
    · intro t
      rw [Fin.append_left]
      exact hc t
    · intro t
      rw [Fin.append_right]
      exact hd t
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]

theorem Short.shift (hx : Short W K x) (p : ℕ) : Short W K (3^p*x) := by
  obtain ⟨k,hk,c,e,hc,rfl⟩ := hx
  refine ⟨k,hk,c,fun t => p+e t,hc,?_⟩
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

theorem Short.scale (hx : Short W K x) (hy : y.natAbs ≤ 3^V) :
    Short (V+W) K (y*x) := by
  obtain ⟨k,hk,c,e,hc,rfl⟩ := hx
  refine ⟨k,hk,fun i => y*c i,e,?_,?_⟩
  · intro i
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul hy (hc i)
  · simp [mul_sum, mul_assoc]

theorem Cube.spread (hy : Cube ps V y) (hx : Short W K x) :
    Short (V+W) (2^ps.length*K) (y*x) := by
  induction ps generalizing y with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    exact hx.scale hy
  | cons p ps ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hy
    rw [List.length_cons,pow_succ, mul_two, add_mul, add_mul, mul_assoc]
    exact (ih ha).add ((ih hb).shift p)

theorem Allowed.spread {d : ℕ} (hy : Allowed d V y) (hx : Short 0 K x) :
    Short V (2^d*K) (y*x) := by
  obtain ⟨_,ps,hd,_,h⟩ := hy
  have hs := h.spread hx
  rw [Nat.add_zero] at hs
  exact hs.mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))

theorem Short.represents {u : ℤ} {n : ℕ} (hu : u ≠ 0)
    (hx : Short W K (u*2^n)) : ∃ k ≤ K, Represents u W n k := by
  obtain ⟨k,hk,c,e,hc,he⟩ := hx
  have hp : 0 < k := by
    by_contra! hh
    obtain rfl := Nat.eq_zero_of_le_zero hh
    simp [hu] at he
  refine ⟨k,hk,hp,1,c,e,by decide,Nat.one_le_pow _ _ (by decide),hc,?_⟩
  rw [he,zpow_natCast]
  push_cast
  ring

theorem Short.of_uniform {P : Finset ℕ} {f : ℕ → ℤ}
    (hf : Uniform P f 1) (hk : P.card ≤ K) : Short 0 K (total P f) := by
  let e := fun i : Fin P.card => (P.equivFin.symm i).val
  refine ⟨P.card,hk,fun i => f (e i),e,?_,?_⟩
  · intro i
    rw [hf _ (P.equivFin.symm i).property,pow_zero]
  · exact (Fintype.sum_equiv P.equivFin.symm _
      (fun i : P => f i.val * 3^i.val) (fun _ => rfl)).trans
      (sum_coe_sort P (fun i => f i * 3^i))

end Sparse406
