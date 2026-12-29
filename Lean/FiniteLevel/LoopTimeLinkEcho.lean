import LoopTimePortBound
/-!
# Thermal swap as a second time difference with one extra link
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {a b c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

variable (β : ℝ) (l : ℕ) (C : ℕ → Spatial N) (w : Tape ℤ)

def linked (h : ℤ) (j : ℕ) : ℝ := echo β l C w (1+j*h)

lemma linked_entry (x y : Tape ℤ) :
    XJ.innerRP β l (read C x) (read C y) = Time.pair β l C y (move 1 x) := by
  simp only [XJ.innerRP,read_real,read_link]
  rw [Time.pair,← moment_move β l C (-1),move_append,move_move,add_neg_cancel,
    move_zero,moment_comm,moment]
  exact congrArg _ (funext (read_append C _ _)).symm

lemma moved_entry (u v : ℤ) :
    (XJ.innerRP β l (read C (move u w)) (read C (move v w))).re =
      echo β l C w (1+v+u) := by
  rw [linked_entry,move_move,pair_move,echo,show v+(u+1) = 1+v+u by ring]

lemma jump_expansion (x y : ℤ) :
    let F := fun U => read C (move x w) U - read C (move y w) U
    (XJ.innerRP β l F F).re = echo β l C w (1+x+x) - echo β l C w (1+x+y) -
      (echo β l C w (1+y+x) - echo β l C w (1+y+y)) := by
  dsimp only
  have a := read_cont C (move x w)
  have b := read_cont C (move y w)
  have c : Continuous (fun U => read C (move x w) U - read C (move y w) U) := a.sub b
  rw [XJ.inner_sub_right _ _ a b c,XJ.inner_sub_left _ _ a b a,
    XJ.inner_sub_left _ _ a b b]
  simp only [Complex.sub_re,moved_entry]

lemma linked_jump (p q h : ℤ) (j : ℕ) (a : p=j*h) (b : q=p+h) :
    let F := fun U => read C (move p w) U - read C (move q w) U
    (XJ.innerRP β l F F).re = secondDifference (linked β l C w h) (2*j) := by
  dsimp only
  rw [jump_expansion]
  simp only [secondDifference,linked,a,b]
  push_cast
  ring_nf

end Bath

#print axioms Bath.linked_entry
#print axioms Bath.moved_entry
#print axioms Bath.jump_expansion
#print axioms Bath.linked_jump

end YMCS.Torus.WilsonLoop.Time
