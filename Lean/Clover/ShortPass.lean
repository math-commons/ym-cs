import ShortGrid
/-!
# A factor of four million on the original Jensen deficit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

theorem widened (r : ℕ) : limit r = 2^22 * (tolerance r / 1024) := by
  unfold limit tolerance
  field_simp
  norm_num

theorem original (B : Schedule) (l j : ℕ)
    (n : exp (FiveBox.offset (B.logs l j)) ≤ (r:ℝ)+1/8)
    (m : deficit (B.logs l j) ≤ limit r)
    (z : ConvexMesh.fine r ≤ B.count j) :
    B.Propagates l j r := by
  have g := grid_short (initial n m z) (B.rotation l j) (B.power_lines l j)
  have f : 0 ≤ FiveBox.offset (B.logs l j) := by
    linarith only [offset_split (B.rotation l j),
      (B.positive_line l j 1 1).1,(B.positive_line l j 1 2).1,(B.positive_line l j 2 2).1]
  apply propagate (p:=FiveBox.bulk (B.logs l j)) (C:=exp (FiveBox.offset (B.logs l j)))
  refine ⟨(by linarith only [one_le_exp_iff.mpr f]),n,?_⟩
  intro t x y a b c h w
  have q : t*x*y ≤ 3*spanAt r^2 := (Nat.mul_le_mul h w).trans_eq (by ring)
  exact g _ _ _ ⟨a,b,c,q⟩

def Frequent (B : Schedule) (l r : ℕ) :=
  ∃ᶠ j in atTop, exp (FiveBox.offset (B.logs l j)) ≤ (r:ℝ)+1/8 ∧
    deficit (B.logs l j) ≤ limit r

theorem Frequent.scalar (h : Frequent B l r) (k : 0 < r) : ThermalBound.Scalar l r :=
  Schedule.scalar_of_grid k ((h.and_eventually (B.finer r)).mono
    fun j t => original B l j t.1.1 t.1.2 t.2)

theorem Frequent.plane (h : Frequent B l r) (k : 0 < r) : Constructed l :=
  construct (h.scalar k)

#print axioms widened
#print axioms original
#print axioms Frequent.scalar
#print axioms Frequent.plane

end YMCS.Marked.FiniteLevel.WindowTest
