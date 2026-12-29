import TorusStressBare
import TorusStressEnergies
/-! Changing the scalar pressure multiplies every finite positive weight by the same factor. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}

def price (q : Mesh 1) (k : ℤ) (m j : ℕ) := (m:ℝ)*j*offset q k

lemma common_price (q : Mesh 1) (k : ℤ) (a : 0 < m) (b : 0 < j) :
    stepList q k m j = fun i => exp (-price q k m j) * bareList k (beta 1 q.a) m j i := by
  have u := (bare_valid k m j (beta_pos q).le).shift (price q k m j)
  refine (step_valid q k m j).unique ⟨u.1,u.2.1,fun n p => ?_⟩
  have d : Torus.Vacuum.Forest.count (dim n m j) = (n:ℝ)*m*j :=
    dim_count ⟨n,by omega⟩ ⟨m,a⟩ ⟨j,b⟩
  have v : panel q k n m j = leafLog (beta 1 q.a) k n m j - n*price q k m j := by
    rw [panel,ShortTrace.normalized,leafLog,price,d]
    ring
  simp only [v]
  exact u.2.2 n p

def direct (k : ℤ) (q : Mesh 1) :=
  bareList k (beta 1 q.a) (q.sides 0).val (q.sides 1).val

lemma list_identity (k : ℤ) (q : Mesh 1) (i : ℕ) :
    singleList k q i =
      exp (-price q k (q.sides 0).val (q.sides 1).val) * direct k q i :=
  congrFun (common_price q k (q.sides 0).property (q.sides 1).property) i

lemma unharmed (k : ℤ) (q : Mesh 1) (i : ℕ) :
    0 < singleList k q i ↔ 0 < direct k q i := by
  rw [list_identity,mul_pos_iff_of_pos_left (exp_pos _)]

end YMCS.Marked.Stress
end
