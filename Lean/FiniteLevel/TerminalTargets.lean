import HalfCut
import UniformComparison
/-!
# Transporting a signed terminal calculation to the five Wilson boxes
Full absolute-to-signed losses are charged only to the exponentially rare
comparison error. No estimate is made by applying that loss to a cell residual.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

variable {r : ℕ} {F G : Logs} {η : ℝ}

def Close (F G : Logs) (η : ℝ) := ∀ s, Boxes s → |F s - G s| ≤ η

lemma offset_close (a : Close F G η) :
    |offset F - offset G| ≤ 2*η := by
  have i := abs_le.mp (a little (.inl rfl))
  have j := abs_le.mp (a big (.inr (.inl rfl)))
  unfold offset bulk
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

theorem residual_close (a : Close F G η) {s : Shape3} (h : Targets s) :
    |7 * errorAt F s - 7 * errorAt G s| ≤ 52*η := by
  have i := abs_le.mp (a little (.inl rfl))
  have j := abs_le.mp (a big (.inr (.inl rfl)))
  have t := abs_le.mp (a s (.inr (.inr h)))
  rcases h with rfl|rfl|rfl
  · rw [(residual_rows F).1,(residual_rows G).1,abs_le]
    constructor <;> linarith only [i.1,i.2,j.1,j.2,t.1,t.2]
  · rw [(residual_rows F).2.1,(residual_rows G).2.1,abs_le]
    constructor <;> linarith only [i.1,i.2,j.1,j.2,t.1,t.2]
  rw [(residual_rows F).2.2,(residual_rows G).2.2,abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2,t.1,t.2]

structure Terminal (G : Logs) (r : ℕ) : Prop where
  count : exp (offset G) ≤ 3/4 * (r:ℝ)
  cells : ∀ s, Targets s →
    |cellDiff G big s| ≤ tolerance r ∧ |cellDiff G s big| ≤ tolerance r

theorem transfer_fit (v : Terminal G r) (u : Close F G (tolerance r/16)) : Fit F r := by
  apply of_cells
  · have h : offset F-offset G ≤ 1/8 := by
      linarith only [(abs_le.mp (offset_close u)).2,tol_small r]
    have j : exp (offset F-offset G) ≤ 4/3 := by
      have t := mul_le_mul_of_nonneg_right
        (add_one_le_exp (-(offset F-offset G))) (exp_pos (offset F-offset G)).le
      rw [← exp_add,neg_add_cancel,exp_zero] at t
      linarith only [t,mul_le_mul_of_nonneg_right h (exp_pos (offset F-offset G)).le]
    have z := mul_le_mul j v.count (exp_pos _).le (by norm_num)
    rw [← exp_add,sub_add_cancel] at z
    linarith only [z]
  intro s h
  have t := abs_le.mp (residual_close u h)
  have b := abs_le.mp (v.cells s h).1
  have c := abs_le.mp (v.cells s h).2
  rw [cell_cancel,abs_le]
  constructor <;> linarith only [t.1,t.2,b.1,b.2,c.1,c.2,cell_cancel G s]

/-- For each of the five boxes, use the depth theorem for the signed
normalization. The same integral G must be used for the separate cell estimates. -/
def Compared (F G : Logs) (r : ℕ) : Prop :=
  ∀ s, Boxes s → ∃ (D : Depth.Data) (N d : ℕ) (C : ℝ) (α E : ℕ → ℝ),
    Depth.Inputs D N d C α E ∧
    F s = log ‖D.original‖ ∧ G s = log ‖D.Z N‖ ∧
    2*exp (-2*C*α N) ≤ tolerance r/16

theorem fit_compared (h : Compared F G r) (v : Terminal G r) : Fit F r := by
  apply transfer_fit v
  intro s u
  obtain ⟨D,N,d,C,α,E,w,f,g,b⟩ := h s u
  rw [f,g]
  exact w.conclusion.trans b

#print axioms offset_close
#print axioms residual_close
#print axioms transfer_fit
#print axioms fit_compared

end FiveBox
end YMCS.Marked.FiniteLevel
