import LoopStepGasBudget
/-!
# Exact interval clearing with all other normalized tensors still present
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

namespace Step
open Reference Vacuum.Forest

namespace Gas
variable {E V κ : Type} [Fintype κ]

variable {ι : Type} {P : ι → Piece E V κ} {s : List ι} {z : ι → ℂ}
  {A : Piece E V κ} {I : Finset E} {f g : Reading E V} {a L : ℝ}

def Pool (a L : ℝ) (P : ι → Piece E V κ) (z : ι → ℂ) (s : List ι)
    (f : Reading E V) := ∀ t : List ι, t.Sublist s → Bound a L (pack P z t f)

def outside (P : ι → Piece E V κ) (I : Finset E) : List ι → List ι
  | [] => []
  | i::s => if Disjoint (P i).slots I then i :: outside P I s else outside P I s

def toll (P : ι → Piece E V κ) (z : ι → ℂ) (I : Finset E) : List ι → ℝ
  | [] => 0
  | i::s => if Disjoint (P i).slots I then toll P z I s
     else (P i).drop (z i) + toll P z I s

omit [Fintype κ] in
theorem outside_le (P : ι → Piece E V κ) (I : Finset E) (s : List ι) :
    (outside P I s).Sublist s := by
  induction s with
  | nil => exact List.Sublist.refl _
  | cons i s ih =>
    rw [outside]
    split
    · exact ih.cons_cons _
    · exact ih.cons _

omit [Fintype κ] in
theorem apart (P : ι → Piece E V κ) (I : Finset E) (s : List ι) :
    ∀ i ∈ outside P I s, Disjoint (P i).slots I := by
  induction s with
  | nil => simp [outside]
  | cons i s ih =>
    rw [outside]
    split
    · rename_i h
      intro j g
      rcases List.mem_cons.mp g with rfl|k
      · exact h
      exact ih j k
    exact ih

theorem toll_nn (P : ι → Piece E V κ) (z : ι → ℂ) (I : Finset E) (s : List ι) :
    0 ≤ toll P z I s := by
  induction s with
  | nil => exact le_rfl
  | cons i s ih =>
    rw [toll]
    split
    · exact ih
    exact add_nonneg ((P i).drop_nn _) ih

theorem Pool.remove (w : Pool a L P z s f) (x : 0 ≤ L) (v : a ≤ 1) (I : Finset E) :
    Bound a (toll P z I s * L) (pack P z s f - pack P z (outside P I s) f) := by
  induction s generalizing f with
  | nil => intro B m; simp [toll,outside,pack]
  | cons i s ih =>
    rw [outside,toll]
    by_cases h : Disjoint (P i).slots I
    · rw [if_pos h,if_pos h,pack,pack,← pack_step,← pack_step]
      apply ih
      intro t e
      rw [pack_step]
      exact w (i::t) (e.cons_cons _)
    have q : Pool a L P z s f := fun _ y => w _ (y.cons i)
    have u := (q _ (List.Sublist.refl _)).deletion
      (A:=P i) (z:=z i) (w _ (List.Sublist.refl _)) x v
    have b := u.add (ih q)
    rw [sub_add_sub_cancel] at b
    rw [if_neg h,if_neg h,add_mul]
    exact b

theorem clear_bound (w : Pool a L P z s f) (x : 0 ≤ L) (v : a ≤ 1)
    (r : Clear A I f) (B : Finset E) (m : E → V) (d : Disjoint B I) :
    ‖A.bracket (pack P z s f) B m‖ ≤
      A.cost * (toll P z I s * L) * Real.exp (a*B.card) := by
  have h := ((w.remove x v I).bracket (mul_nonneg (toll_nn P z I s) x) v A) B m
  have k := r.external (z:=z) (P:=P) (s:=outside P I s)
    (fun i e _ => apart P I s i e) B m d
  have y (f g : Reading E V) : A.bracket (f-g) = A.bracket f - A.bracket g := by
    rw [Piece.bracket,Piece.bracket,Piece.bracket,Piece.act_sub,smul_sub]
    abel
  rwa [y,Pi.sub_apply,Pi.sub_apply,k,sub_zero] at h

end Gas

end Step

#print axioms Step.Gas.outside_le
#print axioms Step.Gas.apart
#print axioms Step.Gas.toll_nn
#print axioms Step.Gas.Pool.remove
#print axioms Step.Gas.clear_bound

end YMCS.Torus.WilsonLoop.Time
