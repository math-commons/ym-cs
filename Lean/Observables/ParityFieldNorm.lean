import ParityFieldProject
/-!
# Bounds for quadratic forms measured on angular directions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation Retained

open YMCS.Curvature.Jet.Response
open YMCS.Degrees YMCS.SeriesGradient
variable {f g : Fields N → ℝ} {a b c t : ℝ}


def AngularBound (t : ℝ) (f : Fields N → ℝ) (a c : ℝ) : Prop :=
  QuadPoly f ∧ 0 ≤ c ∧ ∀ A, |a * (f A - f 0)| ≤ ‖Retained.direction t A‖^2 * c

lemma dir_scale (t a : ℝ) (B : Fields N) :
    Retained.direction t (a • B) = a • Retained.direction t B := by
  funext x
  exact map_smul (directionMap t x) a B

lemma dir_size {t a b : ℝ} {A : Fields N}
    (h : 0 < a) (e : ‖Retained.direction t A‖ ≤ b / a) :
    ‖Retained.direction t (a • A)‖ ≤ b := by
  rw [dir_scale,norm_smul,Real.norm_eq_abs,abs_of_pos h,mul_comm]
  exact (le_div_iff₀ h).mp e

lemma AngularBound.cross (h : AngularBound t f a c) (A B : Fields N) :
    |a * crossTerm f A B| ≤
      (‖Retained.direction t A‖ + ‖Retained.direction t B‖)^2 * c := by
  have x : 2 * (a * crossTerm f A B) = a * (f (A+B) - f 0) - a * (f (A-B) - f 0) := by
    unfold crossTerm
    linear_combination a * h.1.2 A B
  have i : Retained.direction t (A+B) = Retained.direction t A + Retained.direction t B := by
    funext x
    exact map_add (directionMap t x) A B
  have j : Retained.direction t (A-B) = Retained.direction t A - Retained.direction t B := by
    funext x
    exact map_sub (directionMap t x) A B
  have n := (abs_sub _ _).trans (add_le_add (h.2.2 (A+B)) (h.2.2 (A-B)))
  rw [← x,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),i,j] at n
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp
  refine n.trans ?_
  rw [two_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) h.2.1)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2) h.2.1)

lemma AngularBound.priced (h : AngularBound t f a c) {A B : Fields N} {d x y : ℝ}
    (pos : 0 < d) (s : ‖Retained.direction t A‖ ≤ x)
    (w : ‖Retained.direction t (d • B)‖ ≤ y) :
    |a * crossTerm f A B| ≤ (x + y)^2 * c / d := by
  have e : crossTerm f A (d • B) = d * crossTerm f A B :=
    map_smul (crossLinear h.1.1 h.1.2 A) _ _
  have q := h.cross A (d • B)
  rw [e,mul_left_comm,abs_mul,abs_of_pos pos,mul_comm] at q
  exact (le_div_iff₀ pos).mpr (q.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add s w) 2) h.2.1))

#print axioms AngularBound.cross
#print axioms AngularBound.priced
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
