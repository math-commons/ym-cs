import CommonPresentations
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.RootCount YMCS.MeanSeries
open YMCS.Vertices YMCS.OutputRow YMCS.RootSplit
variable {m H τ t β : ℝ} {U : Field (fine l M)} {V : Field M} {k : ℤ}
    (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]

open YMCS.PatchLaw
variable {C : ℝ} {P : Parameters} {F : Field (fine l M) → ℂ}
    {G : RootIndex l M → HighSeries l M} [LinearOrder (Free l M)]

theorem Displays.integral (h : Displays s W P C F G) (a : Tuning s C P) :
    relative ν W P.t (P.δ/P.t) F =
      YMCS.Occurrence.actual (vertices s G) P ν univ (fun _ => 1) := by
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) ν (div_pos (P.tp.trans_le P.td) P.tp)] with X hx
  change varying W F P.t X =
    Complex.exp (YMCS.PatchLaw.exponent (vertices s G) P univ (fun _ => 1) X)
  rw [source_exponent s G h.bound a X hx,h.reads X hx]

def logarithm (s : Scale l m H) (G : RootIndex l M → HighSeries l M)
    (ν : Measure Colour.Triple) (P : Parameters) :=
  ∑ x, part (assigned s G ν P) x

theorem Displays.reconstruct (h : Displays s W P C F G) (a : Tuning s C P) :
    Complex.exp (logarithm s G ν P) = relative ν W P.t (P.δ/P.t) F := by
  rw [h.integral s W ν a]
  exact YMCS.Masked.reconstruct _ _ ν triple_dim (vertex_row s G h.bound a)
    a.slack _ (fun _ => norm_one.le)

theorem Displays.per_link (h : Displays s W P C F G) (a : Tuning s C P)
    (x : Free l M) : ‖part (assigned s G ν P) x‖ ≤ (P.t/P.u)^2 :=
  YMCS.Masked.size _ _ ν triple_dim (vertex_row s G h.bound a)
    a.slack _ (fun _ => norm_one.le) x

variable {D : Window l M}

theorem Displays.actual (h : Displays s W P C F G) (a : Tuning s C P)
    (j : Identifies D W P.t (P.δ/P.t)) (f : Admitted F) :
    D.cut.applyK (heat τ P.t) F V =
      (common ν W P.t (P.δ/P.t) : ℂ) * F U * Complex.exp (logarithm s G ν P) := by
  rw [h.reconstruct s W ν a]
  exact j.absolute W ν P.tp (div_pos (P.tp.trans_le P.td) P.tp) f h.regular

/-- This is a logarithm of the modulus of the original compact
integral. The constant here includes the kernel denominator. -/
theorem Displays.modulus (h : Displays s W P C F G) (a : Tuning s C P)
    (j : Identifies D W P.t (P.δ/P.t)) (f : Admitted F) :
    D.cut.applyK (heat τ P.t) F V ≠ 0 ∧
    Real.log ‖D.cut.applyK (heat τ P.t) F V‖ =
      Real.log (common ν W P.t (P.δ/P.t)) + Real.log ‖F U‖ + (logarithm s G ν P).re := by
  have c := common_pos W ν P.tp (div_pos (P.tp.trans_le P.td) P.tp)
  rw [h.actual s W ν a j f]
  refine ⟨mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr c.ne') h.regular)
    (Complex.exp_ne_zero _),?_⟩
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg c.le,Complex.norm_exp,
    Real.log_mul (mul_ne_zero c.ne' (norm_ne_zero_iff.mpr h.regular)) (Real.exp_pos _).ne',
    Real.log_mul c.ne' (norm_ne_zero_iff.mpr h.regular),Real.log_exp]

end
end YMCS.Torus.Vacuum.Comparison
