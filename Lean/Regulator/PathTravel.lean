import PathAffine
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
variable {X Y : Mat l M} {N j : ℕ} {T : ℝ}

variable (nn : 0 ≤ T) (a : Mesh K T N) (b : Ready h t K T X Y)

include nn a b in
theorem partial_path (j : ℕ) (p : j ≤ N) :
    Shift h t ((j:ℝ)*fee l) X (line X Y (j/(N:ℝ))) := by
  induction j with
  | zero => simpa [line] using stay (t := t) h X
  | succ j ih =>
    obtain ⟨y,D,z⟩ := b
    obtain ⟨k,u⟩ := z _ (fraction a.1 (Nat.le_of_succ_le p))
    have v := (z _ (fraction a.1 p)).2
    have d := step h k u v (segment h y a.1 j)
      (by positivity) (budget a)
    rw [Nat.cast_succ,add_mul,one_mul]
    simpa only [Nat.cast_succ] using Shift.append h (ih (Nat.le_of_succ_le p)) d

include nn a b in
theorem travel : Shift h t ((N:ℝ)*fee l) X (X+Y) := by
  have p : 0 < (N:ℝ) := by exact_mod_cast a.1
  simpa [line,div_self p.ne'] using partial_path h nn a b N le_rfl

theorem invertible_at (b : Ready h t K T X Y) (v : InputValue M) :
    (ev v X).det ≠ 0 := by
  obtain ⟨D,z⟩ := b.2
  have w : price h X K := by simpa [line] using
    (z 0 ⟨le_rfl,by norm_num⟩).1
  obtain ⟨V,c,_⟩ := w
  have g := congrArg Matrix.det (eval_inverse c v)
  rw [det_mul,det_one] at g
  intro n
  rw [n,mul_zero] at g
  exact zero_ne_one g
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
