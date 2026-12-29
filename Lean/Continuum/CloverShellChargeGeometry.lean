import CloverShellChargeChess
import CloverShellFree
/-! Rectangles sharing the spacing and reference. The volume counterterm cancels before passage to the limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

structure Arm (o : ι → Mesh 1) (F : Filter ι) where
  len : ι → ℕ
  big : ∀ j, 2 ≤ len j
  size : ℝ
  pos : 0 < size
  reaches : Tendsto (fun j => (o j).a * (len j:ℝ)) F (𝓝 size)

variable (S U A B : Arm o F)

def rectangle (j : ι) : Mesh 1 :=
  {o j with sides := dim (S.len j) (A.len j) (B.len j)
            counts := by
              intro t
              have s := S.big j
              have a := A.big j
              have b := B.big j
              fin_cases t <;> simp [dim,Torus.Bridge.Chart.length] <;> omega}

lemma rect_ratio (j : ι) : volumeRatio (rectangle S A B j) =
    ((o j).a * (A.len j:ℝ)) * ((o j).a * (B.len j:ℝ)) * ((o j).a * (S.len j:ℝ)) /
      ((o j).a * (o j).ref.val)^3 := by
  have s : 1 ≤ S.len j := by have := S.big j; omega
  have a : 1 ≤ A.len j := by have := A.big j; omega
  have b : 1 ≤ B.len j := by have := B.big j; omega
  simp [volumeRatio,rectangle,lengths,dim,Torus.Bridge.Chart.length,Axis,Fin.prod_univ_three,
    max_eq_right s,max_eq_right a,max_eq_right b]

lemma rect_cancel (j : ι) :
    volumeRatio (rectangle U A B j) = (U.len j:ℝ) / S.len j * volumeRatio (rectangle S A B j) := by
  have h : 0 < (S.len j:ℝ) := by exact_mod_cast (show 0 < S.len j by have := S.big j; omega)
  rw [rect_ratio,rect_ratio,← mul_div_assoc]
  congr 1
  field_simp

theorem penalty_eq (k : ℤ) (j : ι) :
    penalty (beta 1 (o j).a) k (S.len j) (U.len j) (A.len j) (B.len j) =
      balance (rectangle U A B j) k 1 - (U.len j:ℝ) / S.len j * balance (rectangle S A B j) k 1 := by
  rw [balance,balance,rect_cancel S U A B j]
  simp only [mul_one,rectangle,penalty,resizeLog]
  ring

end Unpaired

end YMCS.Marked.Shell
end
