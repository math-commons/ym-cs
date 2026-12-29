import CircuitWrap

/-!
# Shifting the opposite insertion produces every row of the same recurrence
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

open Torus Torus.Rigid Torus.Bridge Chart
open WilsonSlice TimeCycle Plane Strip
open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
open Freeze
open Dominance (markMass markMass_nn)
variable {l : ℕ} {Y : ℕ → Cutoff.Panel}
variable {W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}
variable {L : Fin m → Input → ℂ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι}

variable {X : ι → ℕ → ℝ} {A : Fin d → ℝ} {J R : ι → ℕ}
variable {F : ι → ℕ → ℕ → ℝ} {B : ℝ}

open InfiniteBox (quad quad_limit)
variable {U : ι → ℕ → (Fin 2 → ℂ) → ℝ} {P : ι → ℝ}
variable {z : PairIndex d → ℝ}

open Five.Exterior.Slab.AlongTime
variable {a₀ b₀ r₀ n₀ s₀ t₀ : ι → ℕ} {β₀ : ι → ℝ} {L₀ : ι → Fin m → Input → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {f₀ g₀ : Input → ℂ} {F₀ G₀ : ι → Input → ℂ}

variable {Z : ι → Fin m → ℂ}

open Cyclic
variable {o : Axis} {i₀ j₀ : ℕ}

def opposite (N : Shape) (o : Axis) (k : ℕ) := k*((N o).val-1)

lemma opposite_add (N : Shape) (o : Axis) (k : ℕ) :
    k + opposite N o k = k * (N o).val := by
  have p := (N o).pos
  unfold opposite
  calc
    _ = k * (1+((N o).val-1)) := by rw [mul_add,mul_one]
    _ = _ := by rw [show 1+((N o).val-1) = (N o).val by omega]

lemma push_cancel {N : Shape} (U : Torus.Field N) (f : Input → ℂ) (o : Axis) (k : ℕ) :
    push o k (push o (opposite N o k) f) (input U) = f (input U) := by
  rw [← push_add,opposite_add]
  simpa only [Nat.zero_add,push_zero] using push_wrap U f o 0 k

lemma advance_left (v : With 2 r f₀) (w : With 2 r g₀) (z : o ≠ 2)
    (β : ℝ) (l a b s t k j : ℕ) :
    atBox β l (face 2 r s (push o j f₀) (push o (opposite (dim t a b) o k) g₀)) a b t =
      atBox β l (face 2 r s (push o (k+j) f₀) g₀) a b t := by
  rw [← box_pair_shift (v.push z j) (w.push z _) z β l a b s t k,← push_add]
  simp only [atBox,signed]
  refine congrArg (expectation β (l:ℤ)) (funext fun U => ?_)
  simp only [Function.comp_apply,Freeze.face,Pi.mul_apply,push_back z,push_cancel]

lemma advance_right (v : With 2 r f₀) (w : With 2 r g₀) (z : o ≠ 2)
    (β : ℝ) (l a b s t k j : ℕ) :
    atBox β l (face 2 r s (push o (opposite (dim t a b) o k) f₀) (push o j g₀)) a b t =
      atBox β l (face 2 r s f₀ (push o (k+j) g₀)) a b t := by
  rw [← box_pair_shift (v.push z _) (w.push z j) z β l a b s t k,push_add o k j]
  simp only [atBox,signed]
  refine congrArg (expectation β (l:ℤ)) (funext fun U => ?_)
  simp only [Function.comp_apply,Freeze.face,Pi.mul_apply,push_other z,push_cancel]

#print axioms opposite_add
#print axioms push_cancel
#print axioms advance_left
#print axioms advance_right

end YMCS.Marked.Corner.Circuit
