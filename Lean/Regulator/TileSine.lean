import TileBoundary
import FaceEvents
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

def sinPart (g : SU) (c : Axis) := (color g.val c).re

theorem sine_id (g : SU) : ∑ c, (sinPart g c)^2 = 2*defect g - (defect g)^2 := by
  have t := Vacuum.square g
  simp only [defect,Matrix.trace_fin_two,(quaternion g).1,Complex.add_re,Complex.conj_re,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at t ⊢
  rw [Fin.sum_univ_three]
  norm_num [sinPart,color,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]
  linarith only [t]

theorem sine_small (g : SU) (c : Axis) : (sinPart g c)^2 ≤ 2*defect g :=
  (single_le_sum (s := univ) (f := fun i => (sinPart g i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ c)).trans
    ((sine_id _).trans_le (sub_le_self _ (sq_nonneg _)))

def links (V : Field M) := ∑ x : Site M, ∑ i : Axis, defect (V (x,i))

def faces (U : Field M) : Field M := fun e => face U e.1 (e.2+1) (e.2+2)

lemma face_energy (U : Field M) : links (faces U) = energy U := rfl

def comp (V : Field M) (i c : Axis) : Site M → ℝ := fun x => sinPart (V (x,i)) c

lemma links_nn (V : Field M) : 0 ≤ links V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => db _

theorem comp_sq (V : Field M) (i c : Axis) :
    (L (comp V i c))^2 ≤ 2*links V := by
  rw [square,links,mul_sum]
  exact sum_le_sum fun x _ => (sine_small _ _).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => defect (V (x,j))) (fun _ _ => db _) (mem_univ i))
    (by norm_num))

theorem energy_le (U : Field M) (h : flat 1 U) (r : ℝ)
    (a : ∀ i c, L (comp (faces U) i c) ≤ r) :
    energy U ≤ 9*r^2 := by
  have d (x : Site M) (i : Axis) :
      defect (faces U (x,i)) ≤ ∑ c, (comp (faces U) i c x)^2 := by
    let g := faces U (x,i)
    have l : defect g ≤ 1 := h _ _ _
    exact (show defect g ≤ 2*defect g-(defect g)^2 by nlinarith [db g]).trans_eq
      (sine_id g).symm
  have t (i c : Axis) : ∑ x, (comp (faces U) i c x)^2 ≤ r^2 := by
    rw [← square]
    exact pow_le_pow_left₀ (nn _) (a i c) _
  rw [← face_energy,links,sum_comm]
  calc
    _ ≤ ∑ _ : Axis, ∑ _ : Axis, r^2 := by
      refine sum_le_sum fun i _ => ?_
      refine (sum_le_sum (fun x _ => d x i)).trans ?_
      rw [sum_comm]
      exact sum_le_sum fun c _ => t i c
    _ = _ := by simp [Axis]; ring

end
end YMCS.Torus.Squares
