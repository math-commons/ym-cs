import RealLoss
import HaarBudget
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.Vertices YMCS.PhysicalScalar YMCS.PhysicalRows
variable {τ t : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A 1 1))
    {Y : Laws (fine l M)} {P Q : Parameters} {q K J : ℝ}

variable {m H : ℝ}

variable [LinearOrder (Free l M)] {a B F : ℝ} {p : Budget} {D : Window l M}
    {N : Shape} {Z : Laws N}


def quadCost (P : Parameters) (m K : ℝ) := K * (8/(m*amplitude P))

omit [LinearOrder (Free l M)] in
lemma charge_le (b : 0 < B) (a₀ : 0 < a) (k : ℝ)
    (n : (Fintype.card (Site M) : ℝ) = p.v*B^3)
    (f : (2+k/2) * multiplicity l ≤ p.C*a^2) (j : J ≤ p.R*a) :
    (2+k/2) * ((Fintype.card (Free l M):ℝ)/(a*B)^2) + J/(a*B) ≤ p.charge B := by
  rw [count,n,Budget.charge]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right f
      (show 0 ≤ p.v*B/a^2 from div_nonneg (mul_nonneg p.vol b.le) (sq_nonneg _))).trans_eq ?_)
      <;> field_simp
  · refine (div_le_div_of_nonneg_right j (mul_pos a₀ b).le).trans_eq ?_
    field_simp

theorem real_charge (c : Controls m H W) (d : 0 < m)
    (r : ThreeSources Y W P (a*B)) (u : Setup P Q (a*B))
    (w : Z.positive) (x : Identifies D W P.t (P.δ/P.t)) (hs : 0 ≤ heat τ P.t)
    (h : Y.Regular) (g : Y.good) (v : Y.live 1) (k : 0 ≤ K)
    (e : Centered Y F K J) (ha : 0 < a) (hb : 0 < B) (i : a*B ≤ F)
    (n : (Fintype.card (Site M) : ℝ) = p.v*B^3)
    (f : (2+quadCost P m K/2) * multiplicity l ≤ p.C*a^2) (j : J ≤ p.R*a) :
    (Y.out D.cut hs).live 1 ∧
    |Real.log (Z.scale Y) - Real.log (Z.scale (Y.out D.cut hs))| ≤ p.charge B := by
  have a := e.probe W g r c d (mul_pos ha hb).le i k
  have z := amplitude_pos P
  have t := r.increment u x hs h g v (by positivity) a
  rw [Laws.scale_log w,Laws.scale_log w,add_sub_add_right_eq_sub,abs_sub_comm]
  exact ⟨t.1,t.2.trans (charge_le hb ha _ n f j)⟩

end
end YMCS.Torus.Vacuum.Comparison
