import GridComparison
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)

abbrev Mat (l : ℕ+) (M : Shape) := Coeff (fine l M) (AngleSlot M)
abbrev geo (l : ℕ+) (M : Shape) (h : 0 < r) := actual site (TwoFields.corners l M) h.le

def frames (D : Domain M) (t : ℝ) (A : Mat l M) :=
  ∀ u v, Related D (t/2) u v → ∀ hu : Box u, ∀ hv : Box v,
    ∀ (g : Frames M) (U : Field M), U ∈ D.carrier → rotate g U ∈ D.carrier →
    u = Link.angular (t/2) (rotate g U) → v = Link.angular (t/2) U →
      ev (unitPoint u hu) A = framed (Slice.expand l M g) (ev (unitPoint v hv) A)

def price (h : 0 < r) (A : Mat l M) (K : ℝ) :=
  ∃ R, R * A = 1 ∧ A * R = 1 ∧ Rows (geo l M h) R K

def changeBy (A B V : Mat l M) := V * (A-B)

variable {A B V : Mat l M} (a : V*A = 1) (b : A*V = 1)

include b in
theorem matrix_step (B : Mat l M) : A * (1 - changeBy A B V) = B := by
  rw [changeBy,mul_sub,← mul_assoc,b,one_mul,mul_one,sub_sub_cancel]

theorem eval_mul (v : InputValue M) (A B : Mat l M) :
    ev v (A*B) = ev v A * ev v B := map_mul (evaluate v).mapMatrix A B

include a in
theorem eval_inverse (v : InputValue M) : ev v V * ev v A = 1 := by
  rw [← eval_mul,a]
  exact (evaluate v).mapMatrix.map_one

include b in
theorem read_step (v : InputValue M) (B : Mat l M) :
    ev v A * (1 - ev v (changeBy A B V)) = ev v B := by
  have g : ev v (1 - changeBy A B V) = 1 - ev v (changeBy A B V) := by
    have u : ev v (1 : Mat l M) = 1 := (evaluate v).mapMatrix.map_one
    rw [← u]
    exact map_sub (evaluate v).mapMatrix _ _
  rw [← g,← eval_mul,matrix_step b]

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
