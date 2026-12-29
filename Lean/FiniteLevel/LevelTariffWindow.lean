import LevelTariffPhysical
/-!
# Proportional price on the signed window
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Tariff
open Slope
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Level.Noise
open YMCS.Contour YMCS.LatticePaths
open Comparison.Window Spread Quantity
variable {ε b : ℝ}
variable {l : ℕ+} {M : Shape} {W : Comparison.Window l M}
  {β s r t δ a q h R ρ : ℝ} {G : Field (fine l M) → ℝ} {F : Field (fine l M) → ℂ}
  {I : Laws (fine l M)} {V : Field M} {Y : Field (fine l M)} {f : Frames (fine l M)}
  {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V Y)}
  {ν : Measure Colour.Triple} [ν.IsAddHaarMeasure]
open Vacuum.Angular
variable {P : Modes l M → ℂ} {X : Modes l M}
  {E : Branch l M β 1 A} {g : Frames M}
  {c : ℂ}

variable {x D : ℝ} {k : ℕ}
theorem transfer (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
    (h : Source.Budget ε) (pos : 0 < x) (low : x ≤ 1/2) (ht : 0 < t) (hr : 0 < r)
    (inv : Slice.Admitted I.a) (j : Identifies W Z t r)
    (rep : Quantity.Linear (x*ε) r b P)
    (log : ∀ X ∈ Comparison.Window.balls l M r, varying Z I.a t X = Complex.exp (P X)) :
    Factor ν W Z I (heat 1 t) t r (Tariff.allowance x l M b) := by
  obtain ⟨d,g⟩ := local_price ν h pos low hr rep log
  have z := CubeTest.ratio ν j ht hr inv.meas d
  have e : I.a ∘ Vacuum.project l M = I.a := by
    funext X
    simp only [Function.comp_apply,Vacuum.project,inv.inv]
  rw [e] at z
  obtain ⟨a,u⟩ := log_bounds g
  refine ⟨d,?_,_,a,u,by rw [Complex.exp_log g.nz,z]⟩
  rw [z]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (common_pos Z ν ht hr).ne') d) g.nz


#print axioms transfer

end Tariff

end YMCS.Level.PureGuard
