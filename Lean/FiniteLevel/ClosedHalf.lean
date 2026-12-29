import BulkWilson
/-!
# Matrix transport on a closed half of the time circle
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder
open Torus.Bridge Torus.Bridge.Strip Torus.Bridge.Plane
open WilsonSlice
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G}
  (W : Open X G J ν)

def segment (x : ℕ → X) (v : ℕ → G) (n : ℕ) :=
  W.P (x (n+2)) (x (n+1)) (v (n+1)) *
    chain W (fun i => x (1+i)) (fun i => v (1+i)) n * W.P (x 1) (x 0) (v 0)

lemma segment_eq {x y : ℕ → X} {v w : ℕ → G} {n : ℕ}
    (p : ∀ i, i ≤ n+2 → x i = y i) (q : ∀ i, i < n+2 → v i = w i) :
    segment W x v n = segment W y w n := by
  have c := eq_chain W (x:=fun i => x (1+i)) (y:=fun i => y (1+i))
    (v:=fun i => v (1+i)) (w:=fun i => w (1+i)) (n:=n)
    (fun i _ => p _ (by omega)) (fun i _ => q _ (by omega))
  rw [segment,segment,c,p _ le_rfl,p (n+1) (by omega),q (n+1) (by omega),
    p 1 (by omega),p 0 (by omega),q 0 (by omega)]

theorem segment_reverse (x : ℕ → X) (v : ℕ → G) (n : ℕ) :
    (segment W x v n)ᴴ =
      segment W (fun i => x (n+2-i)) (fun i => (v (n+1-i))⁻¹) n := by
  have d : (chain W (fun i => x (1+i)) (fun i => v (1+i)) n)ᴴ =
      chain W (fun i => x (n+2-(1+i))) (fun i => (v (n+1-(1+i)))⁻¹) n := by
    rw [Strip.adjoint]
    refine eq_chain W (fun i _ => ?_) (fun i _ => ?_)
    · exact congrArg x (by omega)
    · exact congrArg Inv.inv (congrArg v (by omega))
  rw [segment,conjTranspose_mul,conjTranspose_mul,W.reflect,W.reflect,d,segment]
  simp only [Nat.sub_self,Nat.sub_zero,Matrix.mul_assoc]
  simp

lemma cut_chain (x : ℕ → X) (v : ℕ → G) (n : ℕ) :
    chain W x v (n+2) = W.M (x (n+2)) * segment W x v n * W.M (x 0) := by
  rw [chain,show n+1 = 0+1+n by omega,Strip.append]
  simp only [chain,segment,zero_add,add_comm 1 n,Matrix.mul_assoc]

end SiteCut

#print axioms SiteCut.segment_eq
#print axioms SiteCut.segment_reverse
#print axioms SiteCut.cut_chain

end FiveBox
end YMCS.Marked.FiniteLevel
