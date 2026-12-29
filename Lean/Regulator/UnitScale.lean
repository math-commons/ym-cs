import UnitExtract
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

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

def scaleCharge (σ : ℝ) (n : ℕ) := 16*(n+2:ℝ)^3*exp (-(σ*n))

lemma site_estimate (n : ℕ) (h : α ≠ 0)
    (b : ∀ N, SideFloor 1 n N →
      Adjacent (exchangeCost M N σ n) (α^volumeNat N) (W N^volumeNat M)) :
    Adjacent (Forest.count M * scaleCharge σ n) α (extract W n ^ volumeNat M) := by
  let C := 2*Forest.count M * (n+2:ℝ)^3 * exp (-(σ*n))
  have u : Adjacent (8*C) (extract (fun N => α ^ volumeNat N) n)
      (extract (fun N => W N ^ volumeNat M) n) := by
    apply extract_paid
    intro N v f
    exact (b N v).weaken (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left f (mul_nonneg (by norm_num) (Forest.count_pos _).le))
      (exp_pos _).le)
  rw [extract_pow,extract_exact _ h] at u
  exact u.weaken (le_of_eq (by unfold C scaleCharge; ring))

def shiftCharge (σ : ℝ) (n : ℕ) := 8*(n+3:ℝ)^3 * scaleCharge σ n

theorem Exchanged.increment (e : Exchanged W σ n) (v : ∀ M, W M ≠ 0) :
    Adjacent (shiftCharge σ n) (extract W (n+1)) (extract W n) := by
  have b : Adjacent (8*((n+3:ℝ)^3 * scaleCharge σ n)) (extract W (n+1))
      (extract (fun M => extract W n ^ volumeNat M) (n+1)) := by
    apply extract_paid
    intro M h u
    have h' : SideFloor 1 n M := by
      intro j
      have t := h j
      push_cast at t
      linarith
    have g := site_estimate (M := M) (W := W) (σ := σ) n (v M) (fun N => e M N h')
    rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+2 = n+3 by ring] at u
    exact g.weaken (mul_le_mul_of_nonneg_right (by linarith only [u])
      (by unfold scaleCharge; positivity))
  have a : extract W n ≠ 0 := by
    unfold extract alternate
    exact div_ne_zero (div_ne_zero (v _) (v _)) (pow_ne_zero _ (div_ne_zero (v _) (v _)))
  rw [extract_exact _ a] at b
  exact b.weaken (le_of_eq (by unfold shiftCharge; ring))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
