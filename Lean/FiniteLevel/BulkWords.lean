import CapModulus
/-!
# Balanced free walks have trivial transport even across antiperiodic seams
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open LatticePaths

namespace BulkFree

def hopDir (N : Shape) (d : Dir) :=
  if d.2 then star (trans N d.1) else trans N d.1

def walk (N : Shape) (w : List Dir) := (w.map (hopDir N)).prod

lemma extend_walk (N : Shape) (d : Dir) (w : List Dir) :
    walk N (d::w) = hopDir N d * walk N w := by simp [walk]

lemma join_walk (N : Shape) (p q : List Dir) :
    walk N (p ++ q) = walk N p * walk N q := by simp [walk]

lemma cancel_dir (d : Dir) :
    hopDir N d * hopDir N ((links (1:Field N)).rev d) = 1 := by
  rcases d with ⟨i,b⟩
  cases b
  · exact (trans_unitary N i).2
  · exact (trans_unitary N i).1

lemma commute_dirs (N : Shape) (d e : Dir) : Commute (hopDir N d) (hopDir N e) := by
  rcases d with ⟨i,a⟩
  rcases e with ⟨j,b⟩
  have v := trans_comm N i j
  cases a <;> cases b
  · exact v
  · exact (pass j v.symm).symm
  · exact pass i v
  · exact pass i (pass j v.symm).symm

lemma walk_pass (N : Shape) (d : Dir) (w : List Dir) :
    Commute (hopDir N d) (walk N w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons e w h =>
    rw [extend_walk]
    exact (commute_dirs N d e).mul_right h

local instance : BEq Dir := instBEqOfDecidableEq

lemma loop_one (w : List Dir) (b : (links (1:Field N)).balanced w) :
    walk N w = 1 := by
  match w with
  | [] => rfl
  | i :: u =>
    let L := links (1:Field N)
    have c : L.rev i ∈ u := by
      have e := b i
      change _ = List.count (L.rev i) (i :: u) at e
      simp only [List.count_cons,beq_self_eq_true,if_true,beq_iff_eq,L.distinct,if_false] at e
      exact List.count_pos_iff.mp (by omega)
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp c
    rw [extend_walk,join_walk,extend_walk,← Matrix.mul_assoc,(walk_pass N i p).eq,
      Matrix.mul_assoc,← Matrix.mul_assoc (hopDir N i),cancel_dir,Matrix.one_mul,← join_walk]
    exact loop_one (p++q) (L.remainder i _ _ b)
termination_by w.length
decreasing_by subst u; simp

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.extend_walk
#print axioms LocalDet.BulkFree.join_walk
#print axioms LocalDet.BulkFree.cancel_dir
#print axioms LocalDet.BulkFree.commute_dirs
#print axioms LocalDet.BulkFree.walk_pass
#print axioms LocalDet.BulkFree.loop_one

end FiveBox
end YMCS.Marked.FiniteLevel
