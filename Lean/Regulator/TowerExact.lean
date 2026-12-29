import OrbitClaim
import TiltLift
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

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

lemma equal_wind {z w : ℂ} (a : Complex.exp z = 1) (b : Complex.exp w = 1)
    (h : ‖z-w‖ ≤ 1) : z = w := by
  have e := log_small h
  rw [Complex.exp_sub,a,b,div_one,Complex.log_one] at e
  exact sub_eq_zero.mp e.symm

def topLog (p : Setup l τ k) (s : Rect M N) (Y : Laws N) (u : AngleBox M p.c) :=
  perLog p Y (pulledBox s u)

lemma Consistent.upper (v : Consistent p P) (s : Rect M N)
    (U : Field M) (u z : AngleBox M p.c) (i : Presents p U u) (j : Presents p U z) :
    Complex.exp ((Forest.count N:ℂ)*(P u-P z)) = 1 := by
  have h := v U u z i j
  unfold weightAt at h
  have g : (Forest.count N:ℂ) = s.degree * (Forest.count M:ℂ) := by
    rw [mul_comm]
    exact_mod_cast s.size
  rw [g,mul_assoc,Complex.exp_nat_mul,mul_sub,Complex.exp_sub,h,
    div_self (Complex.exp_ne_zero _),one_pow]

theorem Consistent.finite (v : Consistent p P)
    (z : Approaches p γ D σ T₀ F n P)
    (u : Anchor p J' (anchoredLog p J')) (w : ReadAt p γ D N F n J')
    (t : T₀ ≤ T) (g : F ≤ exp (σ*T/2)) (h : SideFloor 1 T N)
    (b : Forest.count N*(2*(2*exp (-(σ*T)))) ≤ 1) (s : Rect M N) :
    Consistent p (topLog p s J') := by
  intro U x y i j
  have k := z T t g s h w
  have a := orbit_exp u w s i j
  have d := v.upper s U x y i j
  have r : topLog p s J' x-topLog p s J' y = P x-P y := by
    apply mul_left_cancel₀ (show (Forest.count N:ℂ) ≠ 0 by exact_mod_cast (Forest.count_pos N).ne')
    apply equal_wind a d
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Forest.count_pos _).le,
      sub_sub_sub_comm]
    rw [two_mul (2*exp (-(σ*T)))] at b
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (k x) (k y)))
      (Forest.count_pos N).le).trans b
  unfold weightAt
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _),← Complex.exp_sub,← mul_sub,r,
    mul_sub,Complex.exp_sub]
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr (v U x y i j)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
