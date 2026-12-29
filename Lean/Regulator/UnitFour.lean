import UnitSize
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

def alternate (a b c d : ℂ) := (a/d) / (b/c)^3

lemma alternate_pow (a b c d : ℂ) (n : ℕ) :
    alternate a b c d ^ n = alternate (a^n) (b^n) (c^n) (d^n) := by
  simp only [alternate,div_pow,← pow_mul,Nat.mul_comm]

lemma alternate_close {a b c d a' b' c' d' : ℂ}
    (q : Adjacent A a a') (u : Adjacent A b b')
    (v : Adjacent A c c') (w : Adjacent A d d') :
    Adjacent (8*A) (alternate a b c d) (alternate a' b' c' d') :=
  ((q.quot w).quot ((u.quot v).power 3)).weaken (by push_cast; exact le_of_eq (by ring))

lemma alternate_same {a b c d : ℕ} (t : a + 3*c = d + 3*b + 1) (h : α ≠ 0) :
    alternate (α^a) (α^b) (α^c) (α^d) = α := by
  have u := congrArg (fun n : ℕ => α ^ n) t
  simp only [pow_add,pow_mul',pow_one] at u
  unfold alternate
  field_simp
  linear_combination u

def tile4 (a b c : ℕ+) : Shape := ![a,b,c]

lemma tile4_size (a b c : ℕ+) :
    volumeNat (tile4 a b c) = a.val*b.val*c.val := by
  have t := Rect.count_map (tile4 a b c)
  rw [← cast_vol] at t
  simp [Axis,tile4,Fin.prod_univ_succ] at t
  rw [mul_assoc]
  exact_mod_cast t

lemma tile4_floor {a b c : ℕ+} (x : T ≤ a.val) (y : T ≤ b.val) (z : T ≤ c.val) :
    SideFloor 1 T (tile4 a b c) := by
  intro i
  rw [one_mul]
  fin_cases i
  · exact x
  · exact y
  · exact z

lemma tile4_bound {a b c : ℕ+} (x : (a.val:ℝ) ≤ T) (y : (b.val:ℝ) ≤ T) (z : (c.val:ℝ) ≤ T) :
    Forest.count (tile4 a b c) ≤ T^3 := by
  rw [← cast_vol,tile4_size,Nat.cast_mul,Nat.cast_mul,pow_succ,sq]
  exact mul_le_mul (mul_le_mul x y (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans x))
    z (Nat.cast_nonneg _) (mul_self_nonneg _)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
