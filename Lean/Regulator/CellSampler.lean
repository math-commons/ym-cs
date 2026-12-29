import CellTape
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Plane
variable {N : Shape} {n : ℕ}

variable (h : (N 2).val = n+1)

def start (h : (N 2).val = n+1) (U : Field N) : StripAt N n := openAt (slices h U)

lemma finds_space (U : Field N) (x : Index) (i : Fin 2) (q : x 2 ≤ n) :
    read (start h U).1 (x 2) (ground N x,i) = input U (x,i.castSucc) := by
  rw [read_eq _ _ (by omega)]
  simp only [start,openAt,slices,links,input,coords]

lemma finds_time (U : Field N) (x : Index) (q : x 2 < n) :
    read (start h U).2 (x 2) (ground N x) = input U (x,2) := by
  rw [read_eq _ _ q]
  simp only [start,openAt,slices,line,Fin.castSucc_mk,input,coords]

lemma lands (x : Index) (i : Axis) (b : Bool) (p : x 2 ≤ r)
    (q : i = 2 → x 2 < r) (c : 2*(j+1)*(r+1) ≤ n+1) :
    atRow r j b 2 x i 2 ≤ n ∧ (i = 2 → atRow r j b 2 x i 2 < n) := by
  have a : 2*(j+1)*(r+1) = 2*j*(r+1)+2*(r+1) := by ring
  have u : (2*j+1)*(r+1) = 2*j*(r+1)+(r+1) := by ring
  rw [a] at c
  by_cases w : i = 2
  · have v := q w
    cases b <;> simp [atRow,w] <;> omega
  cases b <;> simp [atRow,w] <;> omega

lemma base_row (x : Index) (i : Axis) (b : Bool) :
    ground N (atRow r j b 2 x i) = ground N x := by
  simp [ground,atRow]

end Chart

end Bridge

end
end YMCS.Torus
