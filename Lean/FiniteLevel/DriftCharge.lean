import LastTransporter
/-!
# Unpaired determinant with an arbitrary translated closure
The formula is polynomial even when a spatial pivot is singular.
One-spin determinant one is used before raising to the level.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Board
open Matrix MeasureTheory WilsonSlice Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]
open Transport
variable {d : Steps S} {p : Equiv.Perm S}

open Torus.Bridge.Strip Momentum TimeCycle
variable {q n r j : ℕ} {β : ℝ} {F : AllMat (Row S) → Mat J}
  (w : Drift d q) (m : ℤ)


def charge (β : ℝ) (j r : ℕ) (a : Ribbon S n) :=
  (∏ i, tileWeight w m β j a i) * (timeDirac w m a).det ^ r

theorem loop_charge (b : 0 ≤ β) (f : Amplifies (fun z => z^r) F)
    (a : Ribbon S n) :
    loop (w.action f) m (model d b j f) a = charge w m β j r a := by
  rw [loop_product]
  simp_rw [end_formula w m b f]
  rw [product_smul,Matrix.trace_smul,product,f.product,f.read,smul_eq_mul,charge,trace_formula]
  rfl

def value (β : ℝ) (j r t : ℕ) :=
  ∫ a, charge w m β j r a ∂periodic (sides S) (upright S) (t-1)

lemma value_eq (b : 0 ≤ β) (f : Amplifies (fun z => z^r) F) (j t : ℕ) :
    value w m β j r t = Momentum.cylinder (w.action f) (model d b j f) t m := by
  unfold value Momentum.cylinder
  exact integral_congr_ae (Eventually.of_forall fun a => (loop_charge w m b f a).symm)

theorem has_transfer {L y : ℕ} {W : Shifts} (b : 0 ≤ β) (p : 0 < L)
    (v : ∀ t, 0 < t → ∀ i, W t q y i = value w i β j r (t*L)) :
    Transfer L W q y := by
  obtain ⟨J,z,_,_,A,h,_⟩ := unpaired (filled (Row S)) r
  exact w.transfer b j h p (fun t u i => (v t u i).trans (value_eq w i b h j _))

theorem unshifted_positive (b : 0 ≤ β) (j r : ℕ) {L : ℕ} (p : 0 < L) :
    ShortTrace.PositiveSum (fun t => (value w 0 β j r (t*L)).re) := by
  obtain ⟨J,z,_,_,A,h,_⟩ := unpaired (filled (Row S)) r
  simp_rw [value_eq w 0 b h j,Momentum.cylinder,loop_zero (w.equivariant b j h)]
  exact ordinary_positive _ p

end Board

#print axioms Board.loop_charge
#print axioms Board.value_eq
#print axioms Board.has_transfer
#print axioms Board.unshifted_positive

end FiveBox
end YMCS.Marked.FiniteLevel
