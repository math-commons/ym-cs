import LevelVertexCharges
/-!
# The pure cubic correction is real on the physical ball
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
variable {u : Slot l M → ℝ} (h : ∀ i, |u i| ≤ 1)

theorem decomposition (t : ℝ) (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))
    (D : Site (fine l M) → HighSeries l M) (L : Origin l M → HighSeries l M) :
    Slice.test (build s W (allowed s) L D) t u h =
      Slice.test (classical L) t u h + Slice.test (light s W D) t u h := by
  simp [Slice.test,Fintype.sum_sum_type,build,classical,light]

theorem reality (a : Expansion s W τ (allowed s) V U L) (t : ℝ) :
    (Slice.test (classical L) t u h).im = 0 := by
  rw [Slice.test,Fintype.sum_sum_type]
  simp only [classical,Sum.elim_inl,Sum.elim_inr,surplus,map_smul,Complex.real_smul,
    map_zero,mul_zero,sum_const_zero,add_zero,← mul_sum,cubic_value s W a u h]
  simp only [← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_im]

#print axioms decomposition
#print axioms reality

end Vertex

end YMCS.Level.PureGuard
