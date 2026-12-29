import JointSources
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

variable {C : ℝ} {P : Parameters} {F : Field (fine l M) → ℂ}
    {G : RootIndex l M → HighSeries l M}

structure Displays (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))
    (P : Parameters) (C : ℝ) (F : Field (fine l M) → ℂ)
    (G : RootIndex l M → HighSeries l M) : Prop where
  bound : Anchored s C G
  regular : F U ≠ 0
  reads : ∀ X ∈ Window.balls l M (P.δ/P.t), ∀ h : ∀ i, |atSource s P X i| ≤ 1,
    Complex.exp (Slice.test G P.t (atSource s P X) h) = varying W F P.t X

theorem display (b : Represents s W β k (allowed s) G)
    (p : dataPrice s τ k (allowed s) ≤ C) (h : OutputUnits β l P.t) :
    Displays s W P C (density β k) G := by
  refine ⟨promote s b.bound p,mul_ne_zero (Complex.ofReal_ne_zero.mpr (gauge_pos _ _).ne')
    b.regular,?_⟩
  intro X _ a
  rw [b.exact_value _ P.tp h,show s.σ * allowed s = scaleHigh s from rfl,
    atSource_back]

variable {a b e : RootIndex l M → HighSeries l M}

theorem display_paired (x : Represents s W β k (allowed s) a)
    (y : Represents s W β (-k) (allowed s) b) (z : Represents s W β 0 (allowed s) e)
    (h : OutputUnits β l P.t) :
    Displays s W P (price s τ k) (fun Z => (paired β k Z:ℂ)) (signedSum a b e) := by
  refine ⟨combined s x.bound y.bound z.bound,?_,?_⟩
  · apply Complex.ofReal_ne_zero.mpr
    exact mul_ne_zero (gauge_pos _ _).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr x.regular))
  intro X v d
  rw [combined_eval,Complex.exp_sub,Complex.exp_add,div_eq_iff (Complex.exp_ne_zero _)]
  rw [(display s W x le_rfl h).reads X v d,(display s W y le_rfl h).reads X v d,
    (display s W z le_rfl h).reads X v d,positive_ratio]

/-- One and the same scale and tuning for all three laws, including
the positive determinant pair, at the actual nonzero level. -/
theorem joint {B : UnitWilson l M τ} {q : ℝ} (b : FirstChart s τ B q)
    (a : Small q V) (k : ℤ) (h : OutputUnits β l P.t) :
    ∃ W : Form (Slice.bare l M τ energy V (B.center V)), Controls m H W ∧
    ∃ X E Y,
      Displays s W P (price s τ k) (density β k) X ∧
      Displays s W P (price s τ k) (fun Z => (gauge β Z:ℂ)) E ∧
      Displays s W P (price s τ k) (fun Z => (paired β k Z:ℂ)) Y := by
  obtain ⟨W,f,g⟩ := (b.local_form V a).2
  obtain ⟨X,x⟩ := g β k
  obtain ⟨R,y⟩ := g β (-k)
  obtain ⟨E,z⟩ := g β 0
  refine ⟨W,f,X,E,_,display s W x ?_ h,?_,display_paired s W x y z h⟩
  · unfold price
    exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [show (fun Z : Field (fine l M) => (gauge β Z:ℂ)) = density β 0 from
      (funext (empty_eq β)).symm]
    exact display s W z ((le_abs_self _).trans
      (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))) h

end
end YMCS.Torus.Vacuum.Comparison
