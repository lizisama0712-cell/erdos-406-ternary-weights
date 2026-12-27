import Boundary

/-!
# 有限低位窗口的加权估计
Adapts the first-success induction of Ternary.Weighted.Packing and Step,
© 2026 Jorge Camarero Vera, MIT license in NOTICE.md.
The terminal contribution and the varying-window estimates are additional.
-/

namespace FreeShift
open Finset Ternary Ternary.Weighted

noncomputable def rate (s : ℕ → ℝ) (j : ℕ) := ⌈width (s 0) j⌉₊

noncomputable def bill (N : ℝ → ℕ) (s : ℕ → ℝ) (i : ℕ) :=
  (discount i * (N (s i):ℝ))^alpha

variable {E : Finset ℕ} {L b M D : ℝ} {s : ℕ → ℝ} {j : ℕ}
    {w : ℕ → ℝ} {N : ℕ → ℝ → ℕ}

private theorem terminal_mass (hp : 0 < D) (hd : 1024*D ≤ L) (hm : 0 ≤ M)
    (span : ∀ x ∈ E, ∀ y ∈ E, x < y → 1024*((y-x:ℕ):ℝ) ≤ L)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x < y → ⌈D⌉₊ ≤ y-x)
    (hw : ∀ x ∈ E, 0 ≤ w x)
    (hbound : ∀ x ∈ E, w x * (L/(16*D))^alpha ≤ M) :
    ∑ x ∈ E, w x ≤ (256*D/L)*M := by
  have hL : 0 < L := by linarith
  have hh : 1 ≤ L/(16*D) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hsq : (L/(16*D))^2 ≤ (L/(16*D))^alpha := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num [alpha])
  calc
    _ ≤ ∑ _x ∈ E, M/(L/(16*D))^2 := by
      refine sum_le_sum (fun x hx => ?_)
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hsq (hw x hx)).trans (hbound x hx)
    _ = (E.card:ℝ)*(M/(L/(16*D))^2) := by simp
    _ ≤ (L/D)*(M/(L/(16*D))^2) :=
      mul_le_mul_of_nonneg_right (separated_count hp hd span sep) (by positivity)
    _ = _ := by field_simp; ring

private theorem pay_step {f : ℝ → ℕ} (hit : Success b (s 0) (s j) j f) (i : ℕ) :
    bill f (after b s j) i ≤ fee (group j) * bill f s j := by
  have hd : 0 ≤ discount i := by linarith [(discount_bounds i).1]
  have hg := gain_pos (group j)
  unfold bill fee
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (Real.rpow_pos_of_pos hg _),
      mul_comm _ ((gain (group j))^alpha),
      ← Real.mul_rpow hg.le (mul_nonneg hd (Nat.cast_nonneg _))]
  exact Real.rpow_le_rpow (mul_nonneg hg.le (mul_nonneg hd (Nat.cast_nonneg _)))
    (success_credit hit i) alpha_pos.le

private theorem frontier_mass (hb : 1 ≤ b) (hs : Valid b s)
    (hd : 1024*width (s 0) j ≤ L) (hm : 0 ≤ M)
    (hbdy : ¬∀ i, after b s j i < L)
    (span : ∀ x ∈ E, ∀ y ∈ E, x < y → 1024*((y-x:ℕ):ℝ) ≤ L)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x < y → rate s j ≤ y-x)
    (hw : ∀ x ∈ E, 0 ≤ w x)
    (hpos : ∀ x ∈ E, ∀ u : ℝ, 256*b ≤ u → u < L → 0 < N x u)
    (hit : ∀ x ∈ E, Success b (s 0) (s j) j (N x))
    (hcost : ∀ x ∈ E, w x*bill (N x) s j ≤ M) :
    ∑ x ∈ E, w x ≤ (256*width (s 0) j/L)*M := by
  have hp : 0 < width (s 0) j := by linarith [width_big hb hs j]
  have hL : 0 < L := by linarith
  apply terminal_mass hp hd hm span sep hw
  intro x hx
  refine le_trans ?_ (hcost x hx)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (terminal_rank hb hs (hpos x hx) hd hbdy (hit x hx)) alpha_pos.le) (hw x hx)

theorem local_induction (hb : 1 ≤ b) (hL : 0 < L)
    (span : ∀ x ∈ E, ∀ y ∈ E, x < y → 1024*((y-x:ℕ):ℝ) ≤ L)
    (hw : ∀ x ∈ E, 0 ≤ w x)
    (hpos : ∀ x ∈ E, ∀ u : ℝ, 256*b ≤ u → u < L → 0 < N x u)
    (hmono : ∀ x ∈ E, Antitone (N x)) (grow : PairGrowth E b N)
    (k : ℕ) (hs : Valid b s) (hf : ∀ i, s i < L)
    (hm : 0 ≤ M) (sep : ∀ x ∈ E, ∀ y ∈ E, x < y → rate s 0 ≤ y-x)
    (hcost : ∀ x ∈ E, ∀ i, w x * bill (N x) s i ≤ M)
    (cap : ∀ x ∈ E, N x (s 0) ≤ k) :
    ∑ x ∈ E, w x ≤ 2000*M := by
  induction k generalizing E s M with
  | zero =>
    have h : E = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
      (Nat.not_le.mpr (hpos x hx _ hs.1 (hf 0))) (cap x hx))
    rw [h,sum_empty]
    positivity
  | succ k ih =>
    have h0 : 0 < s 0 := by linarith [hs.1]
    let P (x j : ℕ) := 1024*width (s 0) j ≤ L ∧ Success b (s 0) (s j) j (N x)
    have ha : ∀ _u : Unit, 0 < 8/5*s 0 := by intro; positivity
    have hpair (j x : ℕ) (hx : x ∈ E) (y : ℕ) (hy : y ∈ E) (h : x < y)
        (lo : rate s j ≤ y-x) (hi : y-x < rate s (j+1)) : P x j ∨ P y j := by
      have hl : width (s 0) j ≤ ((y-x:ℕ):ℝ) := Nat.ceil_le.mp lo
      have hu : ((y-x:ℕ):ℝ) < width (s 0) (j+1) := Nat.lt_ceil.mp hi
      have ht : 1024*width (s 0) j ≤ L := by linarith [span x hx y hy h]
      obtain ⟨h1,h2⟩ := hs.2 j
      have h3 := h2.trans (mul_le_mul_of_nonneg_right (inflation_bounds j).2.2 h0.le)
      have h4 := h2.trans (mul_le_mul_of_nonneg_right (inflation_bounds j).2.1 h0.le)
      exact (grow _ hs.1 j _ h1 h3 h4 x hx y hy h hl hu).imp
        (fun hh => ⟨ht,hh⟩) (fun hh => ⟨ht,hh⟩)
    obtain ⟨B,J,F,_,hB,hbad,hJ,hF,hdist⟩ :=
      Adaptive.first_success E (rate s) P
        (Adaptive.edge_mono ha (by norm_num : (1:ℝ) < 5/2) ())
        (Adaptive.edge_cover ha (by norm_num : (1:ℝ) < 5/2) ()) sep hpair
    rw [sum_partition E B J F P w hbad hJ hF]
    have boundB : ∑ x ∈ B, w x ≤ M := by
      calc
        _ ≤ ∑ _x ∈ B, M := by
          apply sum_le_sum
          intro x hx
          have he := ((hbad x).mp hx).1
          have he' := hpos x he (s 5) (hs.1.trans (hs.2 5).1) (hf 5)
          have hv : 1 ≤ bill (N x) s 5 := by
            rw [bill,show discount 5 = 1 by norm_num [discount,short],one_mul]
            exact Real.one_le_rpow (by exact_mod_cast he') alpha_pos.le
          exact (le_mul_of_one_le_right (hw x he) hv).trans (hcost x he 5)
        _ ≤ M := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_of_le_one_left hm (by exact_mod_cast hB)
    have valid (j) (hj : j ∈ J) : 1024*width (s 0) j ≤ L := by
      obtain ⟨x,hx⟩ := (hJ j).mp hj
      exact ((hF j x).mp hx).2.1.1
    have boundF (j) (hj : j ∈ J) :
        ∑ x ∈ F j, w x ≤ (cost j:ℝ)*fee (group j)*(2000*M) + (256*width (s 0) j/L)*M := by
      have sub : F j ⊆ E := fun x hx => ((hF j x).mp hx).1
      have wins (x) (hx : x ∈ F j) := ((hF j x).mp hx).2.1.2
      have hp : 0 < width (s 0) j := by linarith [width_big hb hs j]
      have hg := fee_nonneg (group j)
      by_cases fit : ∀ i, after b s j i < L
      · apply le_trans _ (le_add_of_nonneg_right (by positivity))
        have hs' := valid_after (by linarith : 0 < b) hs j
        have reset : rate (after b s j) 0 ≤ cost j * rate s j := by
          exact Adaptive.edge_reset (s:=s) (t:=after b s j) (r:=5/2)
            (a:=fun z : ℕ → ℝ => 8/5*z 0) (j:=j)
            (reset_le (by linarith) hs.1 (hs.2 j).1 (hs.2 j).2)
        have hp' : 0 < rate s j := Nat.ceil_pos.mpr hp
        rw [show (cost j:ℝ)*fee (group j)*(2000*M) =
            cost j*(2000*(fee (group j)*M)) by ring]
        apply sum_thin (F j) (rate s j) (cost j) hp' (cost_pos j) (hdist j)
        intro T hT hgap
        have inc : T ⊆ E := Subset.trans hT sub
        refine ih (E:=T) (fun x hx y hy => span x (inc hx) y (inc hy))
          (fun x hx => hw x (inc hx)) (fun x hx => hpos x (inc hx)) (fun x hx => hmono x (inc hx))
          (fun u hu i a h1 h2 h3 x hx y hy => grow u hu i a h1 h2 h3 x (inc hx) y (inc hy))
          hs' fit (mul_nonneg hg hm) (fun x hx y hy h => reset.trans (hgap x hx y hy h)) ?_ ?_
        · intro x hx i
          calc
            _ ≤ w x * (fee (group j) * bill (N x) s j) :=
              mul_le_mul_of_nonneg_left (pay_step (wins x (hT hx)) i) (hw x (inc hx))
            _ = fee (group j)*(w x * bill (N x) s j) := mul_left_comm _ _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (hcost x (inc hx) j) hg
        · intro x hx
          have hlt := (credit_step (fun i => N x (s i)) (fun i => N x (after b s j i))
            discount j (group j) (fun i => hpos x (inc hx) _ (hs'.1.trans (hs'.2 i).1) (fit i))
            (hmono x (inc hx) (hs.2 j).1) discount_bounds (success_credit (wins x (hT hx)))).1
          exact Nat.le_of_lt_succ (hlt.trans_le (cap x (inc hx)))
      · apply le_trans _ (le_add_of_nonneg_left (by positivity))
        exact frontier_mass hb hs (valid j hj) hm fit
          (fun x hx y hy => span x (sub hx) y (sub hy)) (hdist j)
          (fun x hx => hw x (sub hx)) (fun x hx => hpos x (sub hx)) wins
          (fun x hx => hcost x (sub hx) j)
    apply (add_le_add boundB (sum_le_sum boundF)).trans
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    have h1 := mul_le_mul_of_nonneg_right (trial_bound J) (show 0 ≤ 2000*M by positivity)
    have h2 := mul_le_mul_of_nonneg_right (width_sum h0 hL J valid) hm
    linarith

#print axioms local_induction

end FreeShift
