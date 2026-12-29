import LevelPairedFace
/-!
# Uniform geometric summation on a fixed physical volume band
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

open SiteCut (Place)
variable {l : ℕ+} {M : Shape} {β r q a s p α t δ w : ℝ}
variable {P : Plan l 1} {m n : ℕ} {k : ℕ} {D θ σ : ℝ} {g : Grid D θ k l.val} {R : Shape3} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

variable {V c B : ℝ} {j : ℕ}

structure MeshBound (m : ℕ) (V B : ℝ) (M : Shape) (β : ℝ) : Prop where
  tall : Tall m M
  price : 3 * Forest.count M ≤ V*β^3
  floor : B ≤ β

theorem MeshBound.finer (z : MeshBound m V B M (β/l.val)) (p : 0 < β/l.val) :
    MeshBound m V B (fine l M) β := by
  have h : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.prop
  have e : (l.val:ℝ) * (β/l.val) = β := mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
  refine ⟨fun i => (z.tall i).trans (Nat.le_mul_of_pos_left _ l.prop),?_,
    z.floor.trans ((le_mul_of_one_le_left p.le h).trans_eq e)⟩
  rw [count_dilation,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left z.price (by positivity : 0 ≤ (l.val:ℝ)^3)).trans_eq ?_
  rw [mul_left_comm,← mul_pow,e]

def decay (c β : ℝ) := exp (-(c*β))

theorem sum_three (h : log 3 ≤ c*β) :
    decay (2*c) β + decay (2*c) β + decay (2*c) β ≤ decay c β := by
  unfold decay
  have e := Real.exp_log (by norm_num : (0:ℝ)<3)
  rw [show ∀ x : ℝ, x+x+x=3*x by intro;ring,← e,← Real.exp_add,Real.exp_le_exp]
  linarith only [h]

theorem decay_weaker (h : c ≤ B) (p : 0 ≤ β) : decay B β ≤ decay c β :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h p))

theorem decay_fine (hl : 2 ≤ l.val) (hc : 0 < c) (p : 0 < β/l.val) :
    decay c β ≤ decay (2*c) (β/l.val) := by
  have e : (l.val:ℝ) * (β/l.val) = β := mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
  have v := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ l.val by exact_mod_cast hl) p.le
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (v.trans_eq e) hc.le]

#print axioms MeshBound.finer
#print axioms sum_three
#print axioms decay_weaker
#print axioms decay_fine

end YMCS.Level.PureGuard
