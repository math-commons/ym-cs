import MicroExpand
/-!
# Identifying the first coefficient with the exact signed energy mean
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

def moment (N : Shape) (k : ℤ) (β : ℝ) :=
  expectation β k (fun U : Torus.Field N => (energy U:ℂ))

lemma zeroth (N : Shape) (k : ℤ) (b : 0 ≤ β) (c : ℝ) :
    indexAt N k β c 0 = 0 := by
  simp [indexAt,Micro.coef,Micro.jump,Mirror.Perturb.free,start k b]

lemma moment_deriv (N : Shape) (k : ℤ) (β : ℝ) :
    HasDerivAt (Mirror.Perturb.ratio β k (univ : Finset (Place N))) (moment N k β) 0 := by
  have u := raw_power β k [] (univ : Finset (Place N)) 1
  rw [iteratedDeriv_one] at u
  simp only [Layer.eval,List.map_nil,List.prod_nil,one_mul,sum_mark,pow_one] at u
  rw [moment,← u]
  exact (entire β k [] _ _).hasDerivAt

lemma tangent (N : Shape) (k : ℤ) (b : 0 ≤ β) :
    HasDerivAt (Micro.jump N k β) (moment N k β) 0 := by
  have u := moment_deriv N k β
  have a : Mirror.Perturb.ratio β k (univ : Finset (Place N)) 0 ∈ Complex.slitPlane := by
    rw [start _ b,Complex.mem_slitPlane_iff]
    exact Or.inl (by norm_num)
  have y := (Complex.hasDerivAt_log a).comp 0 u
  rw [start _ b,inv_one,one_mul] at y
  exact y

theorem linear (N : Shape) (k : ℤ) (b : 0 ≤ β) (c : ℝ) :
    indexAt N k β c 1 = (widthAt N β c:ℂ) * moment N k β := by
  simp [indexAt,Micro.coef,(tangent N k b).deriv]

#print axioms zeroth
#print axioms moment_deriv
#print axioms tangent
#print axioms linear

end Halving

end YMCS.Marked.FiniteLevel.Flow
