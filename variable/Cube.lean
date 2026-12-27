import Ternary.Signed.Orbit

/-! # 多重一次多项式在任意 3 幂处的取值

变量表可有重复。每个变量的次数至多为一，所有系数的绝对值至多为 3^W。
递归定义分成常数部分和含第一个变量的部分。
-/

namespace Sparse406
open Finset

def Cube : List ℕ → ℕ → ℤ → Prop
  | [], W, z => z.natAbs ≤ 3^W
  | p :: ps, W, z => ∃ a b : ℤ, Cube ps W a ∧ Cube ps W b ∧ z = a + 3^p * b

variable {ps qs : List ℕ} {x y z : ℤ} {p W V L d : ℕ}

theorem Cube.weaken (hx : Cube ps W x) (hw : W ≤ V) : Cube ps V x := by
  induction ps generalizing x with
  | nil =>
    exact le_trans hx (Nat.pow_le_pow_right (by decide) hw)
  | cons p ps ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    exact ⟨a,b,ih ha,ih hb,rfl⟩

theorem Cube.constant (ps : List ℕ) (hx : x.natAbs ≤ 3^W) : Cube ps W x := by
  induction ps generalizing x with
  | nil => exact hx
  | cons p ps ih =>
    exact ⟨x,0,ih hx,ih (by simp),by simp⟩

theorem Cube.join (hx : Cube ps W x) (hy : Cube ps W y) (p : ℕ) :
    Cube ps (W+p+1) (x+3^p*y) := by
  induction ps generalizing x y with
  | nil =>
    change x.natAbs ≤ 3^W at hx
    change y.natAbs ≤ 3^W at hy
    change _ ≤ _
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_pow]
    change x.natAbs + 3^p*y.natAbs ≤ _
    have h1 := hx.trans (Nat.pow_le_pow_right (n:=3) (by decide) (Nat.le_add_right W p))
    have h2 := Nat.mul_le_mul_left (3^p) hy
    rw [← pow_add,add_comm p W] at h2
    rw [pow_succ]
    omega
  | cons q qs ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    obtain ⟨c,d,hc,hd,rfl⟩ := hy
    exact ⟨a+3^p*c,b+3^p*d,ih ha hc,ih hb hd,by ring⟩

theorem Cube.absorb (hx : Cube (ps ++ p :: qs) W x) : Cube (ps ++ qs) (W+p+1) x := by
  induction ps generalizing x with
  | nil =>
    simp only [List.nil_append] at *
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    exact ha.join hb p
  | cons q ps ih =>
    simp only [List.cons_append] at *
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    exact ⟨a,b,ih ha,ih hb,rfl⟩

theorem Cube.mul (hx : Cube ps W x) (hy : Cube qs V y) : Cube (ps ++ qs) (W+V) (x*y) := by
  induction ps generalizing x with
  | nil =>
    change x.natAbs ≤ 3^W at hx
    rw [List.nil_append]
    induction qs generalizing y with
    | nil =>
      change y.natAbs ≤ 3^V at hy
      rw [Cube,Int.natAbs_mul,pow_add]
      exact Nat.mul_le_mul hx hy
    | cons p qs ih =>
      obtain ⟨a,b,ha,hb,rfl⟩ := hy
      exact ⟨x*a,x*b,ih ha,ih hb,by ring⟩
  | cons p ps ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    rw [List.cons_append]
    exact ⟨a*y,b*y,ih ha,ih hb,by ring⟩

theorem Cube.low (hx : Cube ps W x) (hp : ∀ p ∈ ps, L ≤ p) :
    ∃ c : ℤ, c.natAbs ≤ 3^W ∧ c ≡ x [ZMOD (3:ℤ)^L] := by
  induction ps generalizing x with
  | nil => exact ⟨x,hx,Int.ModEq.refl _⟩
  | cons p ps ih =>
    obtain ⟨a,b,ha,_,rfl⟩ := hx
    obtain ⟨c,hc,he⟩ := ih ha (fun i hi => hp i (List.mem_cons_of_mem p hi))
    refine ⟨c,hc,he.trans ?_⟩
    rw [Int.modEq_iff_dvd,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (hp _ List.mem_cons_self)) _

def Allowed (d W : ℕ) (x : ℤ) : Prop :=
  ¬(3:ℤ) ∣ x ∧ ∃ ps : List ℕ, ps.length ≤ d ∧ (∀ p ∈ ps, 0 < p) ∧ Cube ps W x

theorem Allowed.weaken (hx : Allowed d W x) (hw : W ≤ V) : Allowed d V x := by
  obtain ⟨hu,ps,hd,hp,h⟩ := hx
  exact ⟨hu,ps,hd,hp,h.weaken hw⟩

theorem Allowed.low_or_reduce (hx : Allowed (d+1) W x) (L : ℕ) :
    (∃ c : ℤ, c.natAbs ≤ 3^W ∧ c ≡ x [ZMOD (3:ℤ)^L]) ∨
    Allowed d (W+L) x := by
  obtain ⟨hu,ps,hd,hp,h⟩ := hx
  by_cases ht : ∀ p ∈ ps, L ≤ p
  · exact Or.inl (h.low ht)
  push Not at ht
  obtain ⟨p,hmem,hlt⟩ := ht
  obtain ⟨as,bs,rfl⟩ := List.append_of_mem hmem
  right
  refine ⟨hu,as ++ bs,?_,?_,(Cube.absorb h).weaken (by omega)⟩
  · simp only [List.length_append,List.length_cons] at *
    omega
  · intro t ht
    apply hp t
    simp only [List.mem_append,List.mem_cons] at *
    tauto

end Sparse406
