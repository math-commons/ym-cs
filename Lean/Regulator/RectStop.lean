import RectRoom
import MassTransfer
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
lemma per_volume (h : Forest.Prices p.c₀ D) (f : 1 ≤ F)
    (s : p.response/(p.t₀*F^2) ≤ 1/2) (b : 0 ≤ V) :
    ∃ B : Comparison.Budget, Admissible B p.response V p.t₀ (Forest.slope p.C 0 D) F ∧
      B.v = V ∧ B.K = fixedPart p.response V p.t₀ / F ∧ B.L = p.slope D := by
  have j := response_nn p
  have u := p.power
  have r := slope_nn h
  let B : Comparison.Budget :=
    ⟨1,V,0,0,p.slope D,fixedPart p.response V p.t₀ / F,2*(p.slope D*V+1),1,le_rfl,le_rfl,le_rfl,r,b,
      by positivity,zero_lt_one,by simp⟩
  exact ⟨B,⟨zero_lt_one.trans_le f,u,j,b,s,le_rfl,le_rfl⟩,rfl,rfl,rfl⟩


variable {Q : ℕ → (ℕ → Level) → Prop}

def directPrice (p : Setup l τ k) (D V F : ℝ) :=
  fixedPart p.response V p.t₀ / F + p.slope D * V * F

def Direct (p : Setup l τ k) (D : ℝ) (M : Shape) (F : ℝ) (n : ℕ) (x y : ℝ) :=
  Stopped p M F n x y ∧
    y/(exp x*(source l k M F n).reference) ≤ exp (directPrice p D (count M/F^3) F)

theorem stop_direct (run₀ : Along p Q) (price : Forest.Prices p.c₀ D) (f : p.B ≤ F)
    (s : p.response/(p.t₀*F^2) ≤ 1/2) (t : Tall p.m M)
    (w : Periods p.C₃ p.r p.t p.s₂.r (count M/F^3) M) (n : ℕ) :
    ∃ x y, PathLog p Q M F n x ∧ Direct p D M F n (x n) y := by
  obtain ⟨z,W,m,e,b,run,zq,get⟩ := run₀ n M F f
  obtain ⟨u,_,bal,_,sharp,_,seen⟩ := run
  obtain ⟨I,J,T,plan,loc,en,last,live,_⟩ := seen n le_rfl
  have i : (z 0).grid = inputGrid l n M := by rw [plan.source_grid,m]
  have j : (z 0).coupling = F*l.val^n := by simpa using b 0 (Nat.zero_le _)
  refine ⟨u.offset,J.mass,⟨z,u,I,J,T,m,e,rfl,zq,bal,⟨plan⟩⟩,
    ⟨z,u,I,J,T,plan,m,e,i,j,b,sharp,en,live,rfl,rfl⟩,?_⟩
  obtain ⟨_,ball⟩ := get (by rwa [m]) u I J T plan bal loc
  have q := p.large.trans f
  have g := zero_lt_one.trans_le q
  obtain ⟨B,ad,v,c,a⟩ := per_volume price q s
    (div_nonneg (Forest.count_pos M).le (pow_nonneg g.le 3))
  have vs : B.v = boxSize (z n) := by
    change B.v = Forest.count (z n).grid / (z n).coupling^3
    rw [m,e,v]
  have h := variation plan ad (by rwa [m]) e.ge vs last (by
    intro r
    have u₁ := plan.ball_pair (ball _ le_rfl) r
    exact (u₁.moments price (by rw [e]; exact q) live.1.run
      (Laws.initial _ _ _) (Laws.actual_positive _ _ _)).mixture)
  rw [Laws.scale,live.2,i,j,c,a,v,e] at h
  exact h

lemma Direct.returned {x y : ℝ} (r : Direct p D M F n x y) (f : 0 < F) :
    relativeMass l k M F n y ≤
      exp (discrepancy (source l k M F n) x + directPrice p D (count M/F^3) F) := by
  have s : 0 ≤ F*l.val^n := by positivity
  have q : 0 < (source l k M F n).reference :=
    Laws.reference_pos (Laws.actual_positive _ _ _)
  have e : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖(source l k M F n).trace‖ :=
    (Bridge.Chart.signed_norm s k _).symm
  rw [relativeMass,e]
  apply two_ratios (mul_pos (exp_pos x) q) (source_pos l k M f n) _ r.2
  rw [log_div (mul_pos (exp_pos x) q).ne' (source_pos l k M f n).ne',
    log_mul (exp_pos _).ne' q.ne',log_exp]
  exact le_rfl



end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
