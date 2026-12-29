import PeakFlatMean
/-!
# Reindexing and centering a difference of two means
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

lemma bary_add (f g : α → Colour.Triple) :
    bary (fun a => f a + g a) = bary f + bary g := by
  rw [bary,bary,bary,sum_add_distrib,smul_add]

lemma bary_prod (e : α × β ≃ (Axis → Fin n)) (f : (Axis → Fin n) → Colour.Triple) :
    bary f = bary (fun a => bary (fun b => f (e (a,b)))) := by
  unfold bary
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type,← smul_sum,smul_smul,
    ← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev,mul_comm]

lemma bary_comm (f : α → β → Colour.Triple) :
    bary (fun a => bary (f a)) = bary (fun b => bary (fun a => f a b)) := by
  unfold bary
  rw [← smul_sum,← smul_sum,sum_comm,smul_comm]

theorem bary_even [Nonempty α] (f : α → α → Colour.Triple)
    (v : Colour.Triple) (e : ∀ i j, ‖f i j - v - (v - f j i)‖ ≤ 2*b) :
    ‖bary (fun i => bary (f i)) - v‖ ≤ b := by
  have a := bary_le (b:=2*b) (fun i => bary (fun j => f i j - v - (v - f j i)))
    (fun i => bary_le _ (e i))
  simp only [bary_sub,bary_const] at a
  rw [← bary_comm f] at a
  have eq (x : Colour.Triple) : x - v - (v - x) = (2:ℝ) • (x-v) := by module
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at a
  linarith only [a]

#print axioms bary_prod
#print axioms bary_even

end YMCS.Peak.Lattice
