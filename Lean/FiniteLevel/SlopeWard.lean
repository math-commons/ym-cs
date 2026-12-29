import SlopeFormula
/-!
# The two infinitesimal gauge identities determine every linear response from one scalar
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


abbrev Tensor := Fin 3 → Fin 3 → Fin 3 → ℂ

structure Transverse (T : Tensor) : Prop where
  left : ∀ v : Fin 3 → ℂ, ∀ j, ∑ i, ∑ k, v i * v k * T i k j = 0
  right : ∀ v : Fin 3 → ℂ, ∀ i, ∑ k, ∑ j, v k * v j * T i k j = 0

lemma skew {R : Fin 3 → Fin 3 → ℂ} (a : ∀ v : Fin 3 → ℂ, ∑ i, ∑ j, v i * v j * R i j = 0)
    (i j : Fin 3) : R i j = -R j i := by
  have d (i) : R i i = 0 := by
    simpa [Pi.single_apply,ite_mul,mul_ite] using a (Pi.single i 1)
  have q := a (Pi.single i 1 + Pi.single j 1)
  simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib] at q
  simp [Pi.single_apply,ite_mul,mul_ite,d] at q
  rw [add_comm] at q
  exact eq_neg_of_add_eq_zero_left q

variable {T : Tensor}

theorem Transverse.first (h : Transverse T) (i k j) : T i k j = -T k i j :=
  skew (R:=fun i k => T i k j) (fun v => h.left v j) i k

theorem Transverse.last (h : Transverse T) (i k j) : T i k j = -T i j k :=
  skew (R:=fun k j => T i k j) (fun v => h.right v i) k j

theorem Transverse.fundamental (h : Transverse T) : polar T = T 0 1 2 := by
  unfold polar
  rw [h.last 0 2 1,h.last 1 2 0,h.last 2 1 0,h.first 1 0 2,h.first 2 0 1,h.last 0 2 1]
  ring

#print axioms skew
#print axioms Transverse.first
#print axioms Transverse.last
#print axioms Transverse.fundamental

end YMCS.Terminal.Band
