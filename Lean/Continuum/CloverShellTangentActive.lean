import CloverShellTangentDensity
/-! The cylinder estimate applies to the true displaced density times the heat, angular and Gaussian correction. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

def tilt (t : ℝ) (F : Field (fine l M) → ℂ) (X : Modes l M) :=
  F (moved W t X) * adjust W t X

lemma tilt_value (t : ℝ) (f : F U ≠ 0) (X : Modes l M) :
    tilt W t F X = F U * varying W F t X := by
  simp only [tilt,adjust,moved,varying]
  field_simp

variable [LinearOrder (Free l M)]
lemma display_close (h : Displays s Z₀ P C F D₀) (u : Tuning s C P)
    (e : amplitude P ≤ 1/8) :
    Close (YMCS.Conditioned.product volume (P.δ/P.t)) (tilt Z₀ P.t F) (amplitude P) := by
  have q := close_product (vertices s D₀) P volume (vertex_row s D₀ h.bound u) e
  apply q.scale h.regular
  filter_upwards [product_ae (l := l) (M := M) volume (div_pos (P.tp.trans_le P.td) P.tp)] with X x
  rw [tilt_value _ _ h.regular,← h.reads X x (atSource_small s P X x u),
    ← source_exponent s D₀ h.bound u X x]
  simp only [exponent,field,slot,subset_univ,if_true,one_mul]

end
end YMCS.Torus.Vacuum.Comparison
