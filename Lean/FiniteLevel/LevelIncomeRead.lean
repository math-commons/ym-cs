import LevelAngularEnd
/-!
# Reading the phase from the signed density ledger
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
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace SignedInput
open Orbit
variable {ρ : ℝ} {G : Dens M} {I : Laws M} {c : ℂ}
  {A : Field M → ℝ} {k : ℕ} {ht : 0 < t}
theorem constant_phase (hc : c ≠ 0) (w : ℂ) :
    (‖c * Complex.exp w‖ : ℂ) * Complex.exp (Complex.I * (w.im : ℂ)) =
      (‖c‖:ℂ)/c * (c * Complex.exp w) := by
  rw [norm_mul,Complex.norm_exp,Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc,
    ← Complex.exp_add,mul_comm Complex.I,Complex.re_add_im,← mul_assoc,div_mul_cancel₀ _ hc]

lemma constant_norm (hc : c ≠ 0) : ‖(‖c‖:ℂ)/c‖ = 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hc)]

theorem read (hy : 0 < ρ) (sub : h ≤ ρ) (rep : income A I.a ρ c G) :
    PhaseRows I G ρ h := by
  refine ⟨_,constant_norm rep.1,?_⟩
  intro u hu
  have box : Propagation.Box (divide ρ u) :=
    fun i => scaled_bound hy (by simpa using hu.trans sub : ‖u‖ ≤ 1*ρ) i
  have eq := rep.2 _ box
  rw [atField,← map_smul,divide_read hy] at eq
  rw [eq]
  refine ⟨mul_ne_zero rep.1 (Complex.exp_ne_zero _),?_⟩
  have z := constant_phase rep.1 (-(A (lift u) : ℂ) + chartSum ρ G u)
  rw [Complex.add_im,Complex.neg_im,Complex.ofReal_im,neg_zero,zero_add] at z
  exact z

#print axioms read

end SignedInput

end YMCS.Level.PureGuard
