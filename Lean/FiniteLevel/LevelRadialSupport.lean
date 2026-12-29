import LevelRadialWeight
/-!
# Support and Lipschitz control for a fresh link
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
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
open YMCS.Peak.Lattice
variable {U V W Y : Field M} {C : Schur.Cov M} {A : Field M → ℝ} {G H : Dens M}
  {P : Plan l 1} {n : ℕ} {D : Field M → ℝ} {u v : Space M} {d : ℝ}
open YMCS.AnalyticHistory
open Slice.Continuation.Combined.Axial
lemma half (hy : 0 < y) (hu : ‖u‖ ≤ y/2) (i : AngleSlot M) : ‖scaled y u i‖ ≤ 1/2 := by
  unfold scaled
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact scaled_bound hy (by linarith only [hu]) i

lemma same_slot (z : AtEdge U Y W e d) (hy : ℝ) (i : AngleSlot M) (ne : i.1 ≠ e) :
    scaled hy (Vacuum.coord W) i = scaled hy (Vacuum.coord Y) i := by
  have q : colors (Vacuum.coord W) i.1.2 i.1.1 = colors (Vacuum.coord Y) i.1.2 i.1.1 := by
    rw [angleVec_at,angleVec_at,z.same i.1 ne]
  change ((hy⁻¹*Vacuum.coord W i.1 i.2:ℝ):ℂ) = ((hy⁻¹*Vacuum.coord Y i.1 i.2:ℝ):ℂ)
  have f : Vacuum.coord W i.1 i.2 = Vacuum.coord Y i.1 i.2 := congrArg (· i.2) q
  rw [f]

theorem vary (p : RootChart U e.1 r) (hr : 0 < r) (sm : r ≤ 1/300)
    (hd : 0 ≤ d) (low : d ≤ 2*r^4) (z : AtEdge U Y W e d) (hy : 0 < y) (i : AngleSlot M) :
    ‖scaled y (Vacuum.coord W) i - scaled y (Vacuum.coord Y) i‖ ≤ 6*d/y := by
  by_cases he : i.1 = e
  · have h₁ := p.small e
    have h₂ := (p.step hr (by linarith) low z.after e).1
    have h₃ : ‖colors (Vacuum.coord W) i.1.2 i.1.1 -
        colors (Vacuum.coord Y) i.1.2 i.1.1‖ ≤ 6*d := by
      rw [angleVec_at,angleVec_at,Prod.mk.eta,he,z.fresh]
      exact angle_lip (by linarith) (by linarith) (z.after e)
    change ‖((y⁻¹*Vacuum.coord W i.1 i.2:ℝ):ℂ) - ((y⁻¹*Vacuum.coord Y i.1 i.2:ℝ):ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_sub,abs_mul,
      abs_inv,abs_of_pos hy,div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (colors (Vacuum.coord W) i.1.2 i.1.1 -
      colors (Vacuum.coord Y) i.1.2 i.1.1) i.2).trans h₃
  · rw [same_slot z y i he,sub_self,norm_zero]
    positivity

#print axioms vary

end Higher

end YMCS.Level.PureGuard
