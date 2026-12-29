import ProbeRecover
/-!
# The terminal ratio and the previous observed variation on a recorded return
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
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

theorem truncate (f : ActualRoute l s h σ d n X) (hi : i ≤ n) :
    ActualRoute l s h σ d i X := by
  have u := f.ret
  refine ⟨⟨u.nn,u.high,u.room,u.enters,fun j v => u.cap j (v.trans hi),
    u.bare,fun j v => u.pos j (v.trans hi),fun j v => u.one j (v.trans_le hi)⟩,
    f.delay,fun j v => f.back j (v.trans_le hi),fun j v => f.matchM j (v.trans hi),
    fun j v => f.pos j (v.trans hi),fun j v => f.peak j (v.trans_le hi),
    fun j v => f.step j (v.trans_le hi),f.one,fun j v => f.large j (v.trans hi),
    fun j v => f.cool j (v.trans_le hi),fun j v => f.window j (v.trans_le hi),f.initial⟩

lemma ratio {D : Depth.Data} {C : ℝ} {α : ℕ → ℝ}
    (f : Contour.Chain D n C α) (hi : i < n) :
    D.T i ≤ 2 * (exp (α (i+1)/2) * D.T (i+1)) := by
  have w := make_budget f.margins
  have init : ‖D.original-D.Z 0‖ * exp (4*C*α 0) ≤ D.T 0 := by
    apply (mul_le_mul_of_nonneg_right f.initial (exp_pos _).le).trans
    rw [mul_right_comm,← Real.exp_add,show -4*C*α 0 + 4*C*α 0 = 0 by ring,Real.exp_zero,one_mul]
  have e := through f.real w init hi.le
  exact Depth.absorb (w.big i hi.le) (f.peak i hi).1 (f.t i hi.le)
    (w.early _ hi) e.cap (f.real.real_step _ hi)

lemma previous (f : ActualRoute l s h σ d n X)
    (u : Charged s σ (X 0)) (hi : i < n)
    (e : Receipts s σ X i (uncut l k i (X i)) (held s (X i))) :
    (uncut l k i (X i)).mass ≤
      4 * exp (σ*(X (i+1)).coupling/2) * capMass s (X (i+1)) := by
  have v := (truncate f hi.le).variation u e
  have nn (j) (hj : j ≤ n) : 0 ≤ clockAt l d σ X j := le_trans (by norm_num) (f.large j hj)
  have lo : 0 ≤ σ*(X i).coupling := by
    rw [← reset l d σ X i]
    exact mul_nonneg (by positivity) (nn _ hi.le)
  have dv := (div_le_self (f.ret.pos i hi.le)
    (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num : (0:ℝ)≤4) lo)))
  have z := norm_le_norm_sub_add (asDensity (uncut l k i (X i))) (asDensity (held s (X i)))
  rw [density_mass, density_mass] at z
  have a : (uncut l k i (X i)).mass ≤ 2 * capMass s (X i) := by
    change _ ≤ _ + capMass s (X i) at z
    rw [two_mul]
    exact z.trans (add_le_add_left (v.trans dv) _)
  have t := ratio f.chain hi
  have b : clockAt l d σ X (i+1) ≤ σ*(X (i+1)).coupling := by
    exact (le_mul_of_one_le_left (nn _ hi) f.one).trans_eq (reset _ _ _ _ _)
  calc
    _ ≤ 2 * (2 * (exp (clockAt l d σ X (i+1)/2) * capMass s (X (i+1)))) :=
      a.trans (mul_le_mul_of_nonneg_left t (by norm_num))
    _ = 4 * exp (clockAt l d σ X (i+1)/2) * capMass s (X (i+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [b])) (by norm_num)) (f.ret.pos _ hi)

#print axioms previous

end Probe
end YMCS.Level.PureGuard
