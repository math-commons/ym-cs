import SignedFivePureReadout
/-! A single additional spacing factor per selected cell absorbs the full comparison at linear order. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open MarkFlow
variable {J : Laws N} {X : Comparison.Test N}
open Torus.Vacuum.Forest Torus.Vacuum.Forest.WilsonBall

lemma blocks_inc {δ' : ℝ} (h : δ ≤ δ') (q : Mesh 1) : blocks δ q ≤ blocks δ' q :=
  Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right h q.pos.le)) _

lemma blocks_lower (δ : ℝ) (q : Mesh 1) : δ/q.a ≤ (blocks δ q:ℝ) := by
  simpa only [blocks,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (δ/q.a)).le

lemma linear_credit (p : 0 < δ) (e : 0 < C) (q : Mesh 1) :
    C*beta 1 q.a ≤ (blocks δ q:ℝ)*(C*4/δ) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (blocks_lower δ q) (by positivity))
  have g := q.pos
  rw [beta,mul_one]
  field_simp

lemma debt_paid (k : ℤ) (h : L ∈ sizes) (p : 0 < δ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, q.a^(blocks δ q)*exp (logPrice q k) ≤ 1 := by
  obtain ⟨C,c,t⟩ := log_cost k h
  filter_upwards [t,(spacing L).eventually (gt_mem_nhds (exp_pos (-(C*4/δ))))] with q v y
  refine (mul_le_mul (pow_le_pow_left₀ q.pos.le y.le (blocks δ q))
    (exp_le_exp.mpr (v.trans (linear_credit p c q))) (exp_pos _).le
      (pow_nonneg (exp_pos _).le _)).trans_eq ?_
  rw [← exp_nat_mul,← exp_add,mul_neg,neg_add_cancel,exp_zero]

end YMCS.Marked.Shell.LocalPhase
end
