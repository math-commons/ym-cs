import StraightPower
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

open Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained
open Schur.Estimate
variable (y : Site M) (a : State M) (V : Field M)

lemma block_plus (A B : Kernel (fine l M)) :
    takeBlock l M (A+B) = takeBlock l M A + takeBlock l M B := rfl

lemma block_minus (A B : Kernel (fine l M)) :
    takeBlock l M (A-B) = takeBlock l M A - takeBlock l M B := rfl

lemma block_spin (A : Kernel (fine l M)) (i : Axis) :
    takeBlock l M (A * G (fine l M) i) = takeBlock l M A * G M i := by
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  simp [takeBlock,anchor,G,spin,mul_apply,Fintype.sum_prod_type,ite_and,mul_ite]

lemma block_choice (A B : Kernel (fine l M)) (i : Axis) :
    takeBlock l M (choose (gate (fine l M) i) A B) =
      choose (gate M i) (takeBlock l M A) (takeBlock l M B) := by
  apply cancel_twice
  rw [← block_plus,choose_double,choose_double,block_minus,block_plus,
    block_minus,block_spin,block_spin]

lemma actual_hop (l : ℕ+) (i : Axis) :
    takeBlock l M (kernel (spread l V) i ^ l.val) = kernel V i := by
  rw [hop_pow,block_choice,← star_pow,star_block,power_block,hop_choice V]

theorem first_detector (l : ℕ+) :
    ((axisZ l M).beginOp (spread l V)).det = (dirac V).det := by
  rw [beginZ,block_det,block_minus,block_one,twice,Fin.sum_univ_three,Fin.sum_univ_three,
    block_plus,block_plus,actual_hop,actual_hop,actual_hop,← add_sub_assoc]
end
end YMCS.Torus.WilsonFree.Layers
