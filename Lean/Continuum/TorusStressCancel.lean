import TorusStressDilation
/-! Exact pressure cancellation for signed log increments. The common subtraction contributes three times the volume. -/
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
open Torus.Vacuum.Forest (count)
variable {q : Mesh 1} {S : Shape}

def leafLog (β : ℝ) (k : ℤ) (n m j : ℕ) :=
  Real.log (Z (dim n m j) β k).re

def stepLog (β : ℝ) (k : ℤ) (n m j : ℕ) :=
  (n:ℝ)*(leafLog β k (n+1) m j - leafLog β k n m j)

def dilation (β : ℝ) (k : ℤ) (S : Shape) :=
  let n := (S 2).val
  let m := (S 0).val
  let j := (S 1).val
  (-(stepLog β k n m j)) - stepLog β k m j n - stepLog β k j n m

lemma dim_count (n m j : ℕ+) :
    count (dim n.val m.val j.val) = (n.val:ℝ) * m.val * j.val := by
  rw [count_three]
  change ((Bridge.Chart.length _).val:ℝ) * (Bridge.Chart.length _).val *
    (Bridge.Chart.length _).val = _
  rw [length_val n.pos,length_val m.pos,length_val j.pos]

lemma layer_expand (q : Mesh 1) (k : ℤ) (n m j : ℕ+) :
    -(q.a*n.val) * layer q k n.val m.val j.val =
      -stepLog (beta 1 q.a) k n.val m.val j.val + n.val*(m.val:ℝ)*j.val*offset q k := by
  have u : count (dim (n.val+1) m.val j.val) = ((n.val+1:ℕ):ℝ) * m.val * j.val :=
    dim_count (⟨n.val+1,by omega⟩) m j
  simp only [layer,panel,ShortTrace.normalized,stepLog,leafLog,u,dim_count n m j,Nat.cast_add,Nat.cast_one]
  have e := q.pos
  field_simp
  ring

theorem ticks3_cancel (q : Mesh 1) (k : ℤ) (S : Shape) :
    ticks3 q k S = dilation (beta 1 q.a) k S + 3*count S*offset q k := by
  simp only [ticks3,layer_expand,dilation,count_three S]
  ring

end YMCS.Marked.Stress
end
