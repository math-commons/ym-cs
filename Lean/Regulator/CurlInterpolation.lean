import CurlErasure

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
noncomputable section
open Cells Schur.Window YMCS.FourierMinimum
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {C : Schur.Cov (fine l M)}
variable (x : Site (fine l M)) (i j a : Axis) (p : Mode (fine l M)) (q : Mode M)

open YMCS.MeshCauchy
variable {s T : ℝ}

structure SampleTriple (s T : ℝ) where
  L : ℂ → ℂ
  U : ℂ → ℂ
  V : ℂ → ℂ
  good : ∀ f ∈ [L,U,V], ∀ z, ‖z‖ ≤ s → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ T

namespace SampleTriple
variable (t : SampleTriple s T)
def line (τ : ℝ) (X : Datum) (i j u v : Axis) (z : ℂ) :=
  (if u = i ∧ v = j then t.L z + t.U z * (X.mass z / X.num τ z i) else 0) +
  if v = j then X.posK z i * (t.V z - t.U z * (X.num τ z j / X.num τ z i)) *
    (X.metric τ z u j * X.negK z u) else 0

theorem line_uniform (hs : 0 < s) (hT : 0 < T) (ht : 0 < τ) (u v : Axis) :
    Uniform (fun w : SampleTriple s T × Datum => w.1.line τ w.2 i j u v) := by
  have a : Uniform (fun w : SampleTriple s T × Datum => w.1.L) :=
    ⟨s,T,hs,hT,fun w => w.1.good _ (by simp)⟩
  have b : Uniform (fun w : SampleTriple s T × Datum => w.1.U) :=
    ⟨s,T,hs,hT,fun w => w.1.good _ (by simp)⟩
  have c : Uniform (fun w : SampleTriple s T × Datum => w.1.V) :=
    ⟨s,T,hs,hT,fun w => w.1.good _ (by simp)⟩
  have f := Datum.mass_uniform.div (Datum.num_uniform τ i)
    Datum.margin_pos (fun y => (Datum.num_zero y τ ht.le i).2)
  have g := (Datum.num_uniform τ j).div (Datum.num_uniform τ i)
    Datum.margin_pos (fun y => (Datum.num_zero y τ ht.le i).2)
  unfold line
  refine Uniform.add ?_ ?_
  · by_cases e : u = i ∧ v = j
    · simp only [if_pos e]
      exact a.add (b.mul (f.restrict Prod.snd))
    simp only [if_neg e]
    exact scalar 0
  by_cases d : v = j
  · simp only [if_pos d]
    exact (((Datum.pos_uniform i).restrict Prod.snd).mul
      (c.sub (b.mul (g.restrict Prod.snd)))).mul
        (((Datum.metric_uniform τ ht.le u j).mul (Datum.neg_uniform u)).restrict Prod.snd)
  simp only [if_neg d]
  exact scalar 0

theorem zero_mass :
    ∃ r : ℝ, 0 < r ∧ ∀ (X : Datum) {a : Mode X.grid} {z : ℂ},
      Along a X.dir z → ‖z‖ ≤ r → X.q + a = 0 → X.mass z = 0 := by
  choose r hr g using fun b => (Datum.ratio_uniform b).lower (a := 1/4) (by norm_num)
    (fun y => Datum.ratio_lower y b)
  obtain ⟨b,_,h⟩ := exists_min_image univ r univ_nonempty
  refine ⟨r b,hr b,?_⟩
  intro X a z f m e
  refine sum_eq_zero fun d _ => ?_
  have w := X.tile_mesh f d
  rw [e,Schur.zero_k] at w
  have l : X.ratio z d ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (g d X z (m.trans (h d (mem_univ _)))))
  exact (mul_eq_zero.mp (by simpa using w : X.tile z d * X.ratio z d = 0)).resolve_right l
end SampleTriple

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
