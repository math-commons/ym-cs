import StripCutWordOSSpace
/-! Positive time translation on the generating words is a symmetric algebraic semigroup. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}

def move (s : ℝ≥0) (x : Point A) : Point A :=
  ⟨x.label,x.time+s,add_pos_of_pos_of_nonneg x.pos s.property⟩

def shift (s : ℝ≥0) : Pre A →ₗ[ℂ] Pre A := Finsupp.lmapDomain ℂ ℂ (move s)

lemma shift_single (s : ℝ≥0) (x : Point A) (a : ℂ) :
    shift s (Finsupp.single x a) = Finsupp.single (move s x) a := by
  simp [shift]

lemma shift_ket (s : ℝ≥0) (x : Point A) : shift s (ket x) = ket (move s x) :=
  shift_single s x 1

lemma shift_zero (f : Pre A) : shift 0 f = f := by
  have h : move (A := A) 0 = id := by
    funext x
    simp [move]
  rw [shift,h,Finsupp.lmapDomain_id,LinearMap.id_apply]

lemma shift_add (s t : ℝ≥0) (f : Pre A) : shift (s+t) f = shift s (shift t f) := by
  have h : move (A := A) (s+t) = move s ∘ move t := by
    funext x
    simp [move]
    ring
  rw [shift,h,Finsupp.lmapDomain_comp,LinearMap.comp_apply]
  rfl

lemma kernel_move (s : ℝ≥0) (x y : Point A) : kernel (move s x) y = kernel x (move s y) := by
  simp only [kernel,move]
  congr 1
  ring

lemma shift_symmetric (s : ℝ≥0) (f g : Pre A) :
    ⟪shift s f,g⟫_ℂ = ⟪f,shift s g⟫_ℂ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,inner_add_left,hx,hy]
  | single x a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add,inner_add_right,hx,hy]
    | single y b => rw [shift_single,shift_single,inner_single,inner_single,kernel_move]

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
