import QuotientResult
import OrbitCap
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

open scoped ComplexOrder
open Forest (ph ph_positive ph_mul ph_exp)

lemma bare_at_one (M : Shape) (β : ℝ) (k : ℤ) (j : LawIndex) :
    0 < component (Laws.start M β k) j 1 := by
  have e : Torus.energy (1:Field M) = 0 := by simp [Torus.energy,Torus.face]
  rw [initial_product,detPair]
  exact mul_pos (Complex.zero_lt_real.mpr (gauge_pos _ _))
    (mul_pos (WilsonFlat.phase e _) (WilsonFlat.phase e _))

lemma remove_phase {x y z ξ : ℂ} (a : 0 < x) (b : 0 < y) (c : ‖ξ‖ = 1)
    (h : x = y * ξ * Complex.exp z) : ξ = Complex.exp (-(Complex.I*z.im)) := by
  have e := ph_positive a
  have u : ph ξ = ξ := by simp [ph,c]
  rw [h,ph_mul,ph_mul,ph_positive b,one_mul,u,ph_exp] at e
  rw [Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_left e

lemma Track.at_origin {f : Field M → ℂ} {g : Field N → ℂ} {ξ : ℂ} {t c : ℝ}
    (u : Track s t c f g ξ B) (e : ‖ξ‖ = 1) (a : 0 < f 1) (b : 0 < g 1)
    (h : 0 < c) : Track s t c f g 1 (2*B) := by
  obtain ⟨E,q,m⟩ := u
  let o : AngleBox M c := ⟨0,by simpa using h.le⟩
  have v := (m o).2
  rw [show o.val = 0 by rfl,Continuation.exp_zero,show s.copy 1 = 1 by rfl] at v
  have p := remove_phase (pow_pos a _) b e v
  refine ⟨fun z => -(Complex.I*(E o).im)+E z,continuous_const.add q,fun z => ⟨?_,?_⟩⟩
  · apply (norm_add_le _ _).trans
    rw [norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,two_mul]
    exact add_le_add ((Complex.abs_im_le_norm _).trans (m o).1) (m z).1
  rw [(m z).2,p,Complex.exp_add,mul_one,mul_assoc]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
