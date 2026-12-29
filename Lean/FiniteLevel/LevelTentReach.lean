import LevelTentCharge
/-!
# A pointwise face charge controls all bounded detours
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
theorem reach (V : Field M) (x : Site M) (w : List Dir) :
    dist (locate x) (locate ((links V).endAt x w)) ≤ (w.length:ℝ) := by
  induction w generalizing x with
  | nil => simp [Links.endAt]
  | cons t w ih =>
    have e : dist (locate x) (locate (x+(links V).shift t)) ≤ 1 := by
      rcases t with ⟨i,b⟩
      cases b
      · rw [dist_comm]
        exact (actualGrid M).hop x i
      change dist (locate x) (locate (x + -Prediction.d M i)) ≤ 1
      simpa using (actualGrid M).hop (x + -Prediction.d M i) i
    have eq : (links V).endAt x (t::w) = (links V).endAt (x+(links V).shift t) w := by
      simp [Links.endAt,add_assoc]
    rw [eq,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (w.length:ℝ)]
    exact (dist_triangle _ _ _).trans (add_le_add e (ih _))

def cap (a : ℝ) (j : ℕ) (b : ℝ) := √(exp (a*(6*j+3)) * b)

theorem neighborhood (V : Field M) (x : Site M) (j : ℕ) (ha : 0 < a) :
    Torus.near V x (6*j+3) (cap a j (charge V x a)) := by
  intro w hw i k
  have t₀ : dist (locate x) (locate ((links V).endAt x w)) ≤ 6*(j:ℝ)+3 :=
    (reach V x w).trans (by exact_mod_cast hw.le)
  apply Real.le_sqrt_of_sq_le
  have v₀ := single_face V x ((links V).endAt x w) i k a
  rw [neg_mul,exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _),mul_comm] at v₀
  exact v₀.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left t₀ ha.le)) (charge_nn _ _ _))

#print axioms reach
#print axioms neighborhood

end Tent

end YMCS.Level.PureGuard
