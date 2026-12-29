import BareSources
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.Vertices
open YMCS.Ward
variable {τ : ℝ} (W : Form (Slice.bare l M τ energy 1 1))

variable {z m H β : ℝ} (s : Scale l m H) {k : ℤ}
    {D : Site (fine l M) → HighSeries l M}

open YMCS.RootCount YMCS.PhysicalRows YMCS.Ward.Path
variable {L : Origin l M → HighSeries l M} {P Q : Parameters} {C q : ℝ}

def alpha (s : Scale l m H) (C : ℝ) :=
  factor (highRadius s) (max 1 (supportPrice s C))

lemma alpha_pos (C : ℝ) : 0 < alpha s C :=
  YMCS.PhysicalRows.pos (highRadius_pos s) (lt_max_of_lt_left zero_lt_one)

lemma simultaneous {t B : ℝ} (a : 0 < t) (b : t ≤ cutoff s C / 2) (u : B*t^2 = 1) :
    ∃ P Q, Tuning s C P ∧ P.t = t ∧ P.δ = cutoff s C ∧ P.u = P.δ ∧
      Setup P Q (alpha s C * B) := by
  let K := max 1 (supportPrice s C)
  have p : 0 < K := lt_max_of_lt_left zero_lt_one
  have r := highRadius_pos s
  have e : K * cutoff s C / highRadius s = 1/1048576 := by
    change K * (highRadius s / (1048576 * K)) / highRadius s = _
    field_simp
  have w : t < cutoff s C := by linarith only [a,b]
  let P : Parameters := ⟨t,highRadius s,cutoff s C,cutoff s C,K,a,r,w.le,w.le,
    le_max_left _ _,e.le,e.le.trans (by norm_num)⟩
  obtain ⟨Q,h⟩ := setup (P := P) e.le b u
  exact ⟨P,Q,⟨rfl,le_max_right _ _,w⟩,rfl,rfl,rfl,h⟩

def oneStepCost (l : ℕ+) (a : ℝ) := (5/2) * multiplicity l / a^2

lemma oneStepCost_pos {a : ℝ} (h : 0 < a) : 0 < oneStepCost l a := by
  unfold oneStepCost multiplicity
  positivity

lemma heat_pos {τ t : ℝ} (h : 0 < τ) (v : 0 < t) : 0 ≤ heat τ t := by
  unfold heat
  positivity

variable [LinearOrder (Free l M)] {a B : ℝ} {D' : Window l M}

theorem first_loss (h : 0 ≤ heat τ Q.t)
    (g : FourSources (Laws.start (fine l M) β k) W Q (a*B))
    (j : Identifies D' W Q.t (Q.δ/Q.t)) :
    ((Laws.start (fine l M) β k).out D'.cut h).live 1 ∧
    |((Laws.start (fine l M) β k).out D'.cut h).loss 1| ≤
      oneStepCost l a * Fintype.card (Site M) / B^2 := by
  have r := Laws.start_regular (fine l M) β k
  have y := Laws.initial (fine l M) β k
  have v := Laws.nonzero (fine l M) β k
  have d := FourSources.variation volume g j h r y v
  rw [Laws.zero_loss β k v,sub_zero,count] at d
  refine ⟨(FourSources.actual volume g j h r y v).1,d.trans_eq ?_⟩
  unfold oneStepCost
  rw [mul_pow]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end
end YMCS.Torus.Vacuum.Comparison
