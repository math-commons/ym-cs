import UnitDirection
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

variable {cen : ℝ → ℕ → LawIndex → ℂ}
open Torus.ObservationGrid (SurfaceBound)
open Torus.Bridge.Chart (area)
open Forest (ph)

def signScale (W : Shape → ℂ) (n : ℕ) :=
  extract (fun M => ph (W M)) n

def reference (n : ℕ) := tile4 (low n) (low n) (low n)

def levelPrice (W : Shape → ℂ) (n : ℕ) :=
  log ‖W (reference n)‖ / Forest.count (reference n)

def calibrate (W : Shape → ℂ) (n : ℕ) :=
  Complex.exp (levelPrice W n : ℂ) * signScale W n

lemma phase_extraction {f : Shape → ℝ} (n : ℕ) (v : α ≠ 0)
    (u : ∀ M, SideFloor 1 n M → Forest.count M ≤ (n+2:ℝ)^3 →
      Adjacent A (α ^ volumeNat M * W M) (Complex.exp (f M:ℂ))) :
    Adjacent (8*A) (signScale W n) (ph α)⁻¹ := by
  have d : Adjacent (8*A) (signScale W n)
      (extract (fun M => (ph α)⁻¹ ^ volumeNat M) n) :=
    extract_paid n (fun M h t => (u _ h t).orientation v)
  rwa [extract_exact n (inv_ne_zero (ph_unit v))] at d

lemma calibrated {r : ℝ} (v : α ≠ 0)
    (e : Adjacent A (signScale W n) (ph α)⁻¹) (h : r = log ‖α‖ + levelPrice W n) :
    Adjacent A (α * calibrate W n) (Complex.exp (r:ℂ)) := by
  unfold calibrate
  rw [← mul_assoc,h,Complex.ofReal_add,Complex.exp_add,← Complex.ofReal_exp (log ‖α‖),
    exp_log (norm_pos_iff.mpr v)]
  have w := e.scale (α * Complex.exp (levelPrice W n : ℂ))
  rwa [ph,inv_div,show α * Complex.exp (levelPrice W n : ℂ) * ((‖α‖:ℂ)/α) =
      (‖α‖:ℂ) * Complex.exp (levelPrice W n : ℂ) by field_simp] at w

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
