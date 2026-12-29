import ScalarInputs
import PositiveTraces
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open YMCS.Vertices

def multiplicity (l : ℕ+) : ℝ := 2*(l.val:ℝ)^3 + 1

theorem count (l : ℕ+) (M : Shape) :
    (Fintype.card (Free l M):ℝ) = multiplicity l * Fintype.card (Site M) := by
  have e : Fintype.card (Site (fine l M)) = l.val^3 * Fintype.card (Site M) := by
    have j (N : Shape) : Fintype.card (Site N) = ∏ i, (N i).val := by simp [Site]
    rw [j,j]
    simp only [fine,PNat.mul_coe,prod_mul_distrib,prod_const,
      card_univ,show Fintype.card Axis = 3 by simp [Axis]]
  rw [free_count,e,multiplicity]
  push_cast
  ring

namespace FourSources
variable {τ : ℝ} {A : Field (fine l M) → ℝ}
    {H : Form (Slice.bare l M τ A 1 1)} {P : Parameters}
    {Y : Laws (fine l M)} {D : Window l M} [LinearOrder (Free l M)]
    {a B v C : ℝ} {N : Shape} {W : Laws N}

/-- The step in the terminal-to-bare direction of the calibration.
No scalar identity is required as a hypothesis. The input is the
pointwise exponential representation on the actual retained balls. -/
theorem measured (f : FourSources Y H P (a*B)) (ha : 0 < a)
    (j : Identifies D H P.t (P.δ/P.t)) (hs : 0 ≤ heat τ P.t)
    (h : Y.Regular) (y : Y.good) (u : Y.live 1) (w : W.positive)
    (n : (Fintype.card (Site M) : ℝ) = v*B^3)
    (b : 5/2 * multiplicity l ≤ C * a^2) :
    (Y.out D.cut hs).live 1 ∧
    SourceRows.Step (Real.log (W.scale Y) - Real.log (W.scale (Y.out D.cut hs))) B v C := by
  have e := actual volume f j hs h y u
  refine ⟨e.1,.integral volume triple_dim P a (multiplicity l) ha f.G f.F f.E f.B f.T
    f.phys f.empty f.paired f.fourth f.same ((count l M).trans (congrArg _ n)) b ?_⟩
  rw [Laws.scale_log w,Laws.scale_log w,add_sub_add_right_eq_sub,abs_sub_comm,e.2]
  rfl

theorem bound (f : FourSources Y H P (a*B)) (ha : 0 < a)
    (j : Identifies D H P.t (P.δ/P.t)) (hs : 0 ≤ heat τ P.t)
    (h : Y.Regular) (y : Y.good) (u : Y.live 1) (w : W.positive)
    (n : (Fintype.card (Site M) : ℝ) = v*B^3)
    (b : 5/2 * multiplicity l ≤ C * a^2) (hb : 0 < B) (hv : 0 ≤ v) :
    |Real.log (W.scale Y) - Real.log (W.scale (Y.out D.cut hs))| ≤ C*v*B := by
  refine (SourceRows.increment (f.measured ha j hs h y u w n b).2 hb hv).trans_eq ?_
  field_simp

end FourSources

end
end YMCS.Torus.Vacuum.Comparison
