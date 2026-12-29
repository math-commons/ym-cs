import UnitReference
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
open YMCS.Torus.ShortTrace
variable {R : ℝ}
variable {Q₀ : Shape → ℂ} {f₀ : Shape → ℝ}

variable {δ₁ B₀ : ℝ}

variable {j₁ L : ℝ}
variable {Qhist : ℝ → ℕ → Shape → ℂ}
lemma Reads.nearby_amount (r : Reads R F A α f₀ Q₀) (q : α ≠ 0)
    (v : FitsIndex R F) :
    |displace R F Q₀ α-f₀ (reference ⌈R*F⌉₊)/Forest.count (reference ⌈R*F⌉₊)| ≤ A := by
  let M := reference ⌈R*F⌉₊
  have m := r.restricted M (reference_index v)
  have h := m.modulus (Complex.exp_ne_zero _)
  have b := right_ne_zero_of_mul (m.rev.live (Complex.exp_ne_zero _))
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ q)) (norm_ne_zero_iff.mpr b),
    norm_pow,log_pow,cast_vol,Complex.norm_exp,Complex.ofReal_re,log_exp] at h
  have z : 1 ≤ Forest.count M := by
    rw [← cast_vol]
    exact_mod_cast (show 1 ≤ volumeNat M from Fintype.card_pos)
  have t := Forest.count_pos M
  have e : displace R F Q₀ α - f₀ M / Forest.count M =
      (Forest.count M*log ‖α‖ + log ‖inlet R F Q₀ M‖ - f₀ M) / Forest.count M := by
    unfold displace levelPrice
    change log ‖α‖ + log ‖inlet R F Q₀ M‖ / Forest.count M - _ = _
    field_simp
  rw [e,abs_div,abs_of_pos t]
  exact (div_le_self (abs_nonneg _) z).trans h

lemma Reads.noisy (r : Reads R F A α f₀ Q₀) (q : α ≠ 0)
    (v : FitsIndex R F) (s : Reads R F A α f₀ W) :
    Adjacent (10*A) (α*siteFactor R F W) (Complex.exp (displace R F Q₀ α:ℂ)) := by
  have a := r.nearby_amount q v
  have b := s.nearby_amount q v
  have d : |displace R F W α - displace R F Q₀ α| ≤ 2*A := by
    rw [abs_le] at a b ⊢
    constructor <;> linarith only [a,b]
  apply ((s.site v q).trans (B := 2*A) ?_).weaken (le_of_eq (by ring))
  exact ⟨((displace R F W α - displace R F Q₀ α:ℝ):ℂ), by rwa [Complex.norm_real,Real.norm_eq_abs],by
    rw [Complex.ofReal_sub,← Complex.exp_add,add_sub_cancel]⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
