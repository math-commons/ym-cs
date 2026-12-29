import StripCutWordTile
/-! Pointwise positions of every mask on each oriented patch. -/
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
open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical MatrixOrder
open Bridge YMCS.Torus.Bridge.Strip
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {d m : ℕ}

lemma forward_read (u : Tape A d) (z : Patch A B d) :
    (forward B d u).f z = ∏ i, (u i).f (z.1 i) := by
  induction d with
  | zero => simp [forward,slice,Mask.pull]
  | succ n ih =>
    rw [forward,concat_eq,Fin.prod_univ_succ,ih]
    apply congrArg₂ (· * ·)
    · rfl
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold right
    congr 2
    apply congrArg z.1
    apply Fin.ext
    simp
    omega

lemma backward_read (u : Tape A d) (z : Patch A B d) :
    (backward B d u).f z = ∏ i, (u i).f (z.1 ⟨d-i.val,by omega⟩) := by
  induction d with
  | zero => simp [backward,slice,Mask.pull]
  | succ n ih =>
    rw [backward,concat_eq,Fin.prod_univ_succ,ih,mul_comm]
    apply congrArg₂ (· * ·)
    · rfl
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold left
    congr 2
    apply congrArg z.1
    apply Fin.ext
    simp

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
