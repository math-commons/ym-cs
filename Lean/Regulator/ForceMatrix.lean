import MetricMesh

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

open YMCS.FourierMinimum
variable {τ β : ℝ} {C : Cov M}

def unit (j : Axis) (i : Axis) : ℂ := if i = j then 1 else 0

def mat (C : Cov M) (q : Mode M) (i j : Axis) :=
  ∑ b, (FourierMinimum.face (h C q) (Schur.k q) b i:ℂ) *
    conj (Schur.k q b) * wedge (Schur.k q) (unit j) b i

lemma column (j : Axis) (v : Axis → ℂ) :
    (∑ i, unit i j * v i) = v j := by simp [unit]

lemma mat_apply (C : Cov M) (q : Mode M) (i : Axis) (v : Axis → ℂ) :
    (∑ j, mat C q i j * v j) = ∑ b, (FourierMinimum.face (h C q) (Schur.k q) b i:ℂ) *
    conj (Schur.k q b) * wedge (Schur.k q) v b i := by
  simp only [mat,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  simp only [wedge,mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,column]

theorem current_apply (hc : Positive C) (v : Data M) (q : Mode M) (i : Axis) :
    current C v q i = ∑ j, mat C q i j * v q j := by
  rw [mat_apply,current]
  by_cases p : q = 0
  · simp [p,zero_k]
  rw [if_neg p,face_force (denom hc p)]

namespace Datum
def matrix (x : Datum) (τ : ℝ) (z : ℂ) (i j : Axis) :=
  ∑ b, x.metric τ z b i * x.negK z b * wedge (x.posK z) (unit j) b i

theorem matrix_uniform (ht : 0 ≤ τ) (i j : Axis) :
    Uniform (fun y : Datum => fun z => y.matrix τ z i j) := by
  refine finite_sum (fun y : Datum => fun z b =>
    y.metric τ z b i * y.negK z b * wedge (y.posK z) (unit j) b i) ?_
  intro b
  exact ((metric_uniform τ ht b i).mul (neg_uniform b)).mul
    (((pos_uniform b).mul (MeshCauchy.scalar (unit j i))).sub
      ((pos_uniform i).mul (MeshCauchy.scalar (unit j b))))

theorem matrix_mesh (x : Datum) {C : Cov x.grid} {a : Mode x.grid} (hc : Positive C)
    (f : x.Realizes τ C) (g : Along a x.dir z) (d : x.den τ z ≠ 0) (i j : Axis) :
    x.matrix τ z i j = mat C (x.q+a) i j := by
  refine sum_congr rfl (fun b _ => ?_)
  rw [x.neg_mesh g,wedge,x.pos_mesh g,x.pos_mesh g]
  by_cases p : x.q+a = 0
  · simp [p,zero_k]
  rw [x.metric_mesh τ hc f g p d,wedge]

end Datum
end
end YMCS.Torus.Schur.Window
