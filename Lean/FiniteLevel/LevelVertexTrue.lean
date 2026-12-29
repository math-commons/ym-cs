import LevelVertexReality
/-!
# The real cubic sector and the full light sector exponentiate to the physical density
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {W : Form (Slice.bare l M τ energy V U)} {k : ℤ}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
def logAt (s : Scale l m H) (t δ : ℝ) (W : Form (Slice.bare l M τ energy V U))
    (L : Origin l M → HighSeries l M) (D : Site (fine l M) → HighSeries l M)
    (X : Modes l M) :=
  ((value s t δ (classical L) X).re : ℂ) + value s t δ (light s W D) X

theorem identified (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (a : Expansion s W τ (allowed s) V U L)
    (b : Relative W s U k (allowed s) D) (w : Controls m H W)
    (scale : OutputUnits β l t) (X : Modes l M)
    (hx : X ∈ Comparison.Window.balls l M (δ/t)) :
    varying W (density β k) t X = Complex.exp (logAt s t δ W L D X) := by
  let h := small ht hd cut hx
  have y := build_value s W (arg s t X) h a b w (allowed_pos s).le le_rfl ht scale
  rw [decomposition,back s ht] at y
  rw [← y,logAt,read ht hd cut (class_row a) X hx,read ht hd cut (light_row b w) X hx]
  have e := Complex.re_add_im (Slice.test (classical L) t _ h)
  rw [reality h a,Complex.ofReal_zero,zero_mul,add_zero] at e
  rw [e]

#print axioms identified

end Vertex

end YMCS.Level.PureGuard
