import GramExpenses
/-!
# Replacing only the carried real term in the signed factorization
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison YMCS.SeriesGradient
noncomputable section
variable {l : ℕ+} {M : Shape} {r ρ t J m H d δ τ β K : ℝ}
  {G : Dens M} {w : Ledger} {A Q : Field M → ℝ} {I : Laws M} {k : ℕ}
variable {A₀ : Field (fine l M) → ℝ}
  {B E : Branch l M β τ A₀} {s : Layer t} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  {V : SeriesMat l M} {z : ℝ}
  (u : AngleSlot M → ℝ) (hu : Propagation.Box u)
  (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)
  (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
  {F : Dens (fine l M)}

lemma scalar_join {a B u : ℝ} {c z H Y L F I₀ : ℂ}
    (pos : 0 < a) (center : ‖c‖ * Real.exp Y.re = Real.exp (u + F.re))
    (eq : Complex.exp (z + L) = Complex.exp H * I₀) :
    ‖(a:ℂ)*c * Complex.exp (-(B:ℂ)) * (Complex.exp (H+Y) * I₀)‖ =
      Real.exp ((Real.log a + u + z.re) + (L + F).re - B) := by
  rw [add_comm H Y,Complex.exp_add Y,mul_assoc (Complex.exp Y),← eq]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,Complex.norm_exp,
    Complex.neg_re,Complex.ofReal_re,Complex.add_re]
  calc
    _ = a * (‖c‖ * Real.exp Y.re) * Real.exp (-B + (z.re + L.re)) := by
      rw [Real.exp_add (-B)]; ring
    _ = _ := by
      rw [center,← Real.exp_log pos,← Real.exp_add,← Real.exp_add,Real.log_exp]
      congr 1
      ring

namespace Realization
variable {c : ℂ} {G₀ : Dens (fine l M)} {I₀ : Laws (fine l M)} {b : ℝ}
  (tr : ReadsRoots E (halfWidth s*d) (m/2) (H+m/2) (j.matrix d) V)

include hu p a f h tr pr room in
theorem center_comparison (inc : income A₀ I₀.a ρ c G₀) (ri : RealIncome A₀ I₀ ρ b F) :
    ‖c‖ * Real.exp (YMCS.SeriesGradient.total (centerRows j V d z ρ G₀) u).re =
    Real.exp (b + (YMCS.SeriesGradient.total (centerRows j V d z ρ F) u).re) := by
  obtain ⟨x,hx,ex,sx⟩ := j.center_value p a f h pr room tr G₀ u hu
  obtain ⟨y,hy,ey,sy⟩ := j.center_value p a f h pr room tr F u hu
  have l := congrArg norm (inc.2 x hx)
  have r₀ := ri y hy
  rw [ex,norm_mul,Complex.norm_exp,Complex.add_re,Complex.neg_re,Complex.ofReal_re,
    add_comm,Real.exp_add,← mul_assoc] at l
  rw [ey,sub_eq_add_neg,Real.exp_add (b+_)] at r₀
  rw [sx,sy]
  exact mul_right_cancel₀ (Real.exp_pos _).ne' (l.symm.trans r₀)

end Realization
#print axioms scalar_join
#print axioms Realization.center_comparison

end
end YMCS.Torus.Vacuum.Slice.Continuation
