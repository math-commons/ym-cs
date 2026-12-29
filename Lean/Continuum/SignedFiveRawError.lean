import SignedFiveAnchorCriterion
/-! Track uniform size and absolute error in a finite signed moment calculation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

structure RawError (C ε : ℝ) (u v : ℂ) : Prop where
  left : ‖u‖ ≤ C
  right : ‖v‖ ≤ C
  close : ‖u-v‖ ≤ C*ε

lemma RawError.pos (a : RawError C ε u₀ v₀) : 0 ≤ C :=
  le_trans (norm_nonneg _) a.left

lemma RawError.add (a : RawError C ε u₀ v₀) (b₀ : RawError E ε z₀ w₀) :
    RawError (C+E) ε (u₀+z₀) (v₀+w₀) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add a.left b₀.left),
    (norm_add_le _ _).trans (add_le_add a.right b₀.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add a.close b₀.close)

lemma RawError.sub (a : RawError C ε u₀ v₀) (b₀ : RawError E ε z₀ w₀) :
    RawError (C+E) ε (u₀-z₀) (v₀-w₀) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add a.left b₀.left),
    (norm_sub_le _ _).trans (add_le_add a.right b₀.right),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add a.close b₀.close)

lemma RawError.mul (a : RawError C ε u₀ v₀) (b₀ : RawError E ε z₀ w₀) :
    RawError (2*C*E) ε (u₀*z₀) (v₀*w₀) := by
  have c₀ := a.pos
  have e := b₀.pos
  have v : C*E ≤ 2*C*E := by nlinarith
  constructor
  · rw [norm_mul]
    exact (mul_le_mul a.left b₀.left (norm_nonneg _) c₀).trans v
  · rw [norm_mul]
    exact (mul_le_mul a.right b₀.right (norm_nonneg _) c₀).trans v
  rw [show u₀*z₀-v₀*w₀ = (u₀-v₀)*z₀+v₀*(z₀-w₀) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul a.close b₀.left (norm_nonneg _)
    ((norm_nonneg _).trans a.close)) (mul_le_mul a.right b₀.close (norm_nonneg _) c₀)).trans_eq
      (by ring)

end YMCS.Marked.Shell.LocalPhase
end
