import BoxWordEnvelope

/-!
# Separation of any collection of reflected copies in physical space
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}

def periods (a b c : ℕ) : Period := ![length a,length b,length c]

def Inside (P : Plan m) (L : Period) :=
  L ∈ sizes ∧ Function.Injective P.pos ∧ ∀ j i, 0 < P.pos j i ∧ P.pos j i < L i / 2

lemma inside (h : Valid P) (A : Room P a) (B : Room P b) (D : Room P c) :
    Inside P (periods a b c) := by
  refine ⟨?_,h.1,fun j i => ⟨h.2 j i,?_⟩⟩
  · intro i
    fin_cases i
    · exact BoxControl.positive A.1
    · exact BoxControl.positive B.1
    exact BoxControl.positive D.1
  have q {n : ℕ} (z : Room P n) (k : Axis) : P.pos j k < length n/2 := by
    unfold BoxControl.length
    linarith [(z.2 j k).2]
  fin_cases i
  · exact q A 0
  · exact q B 1
  exact q D 2

def posAt (P : Plan m) (L : Period) (v : Vertex × Fin m) (i : Axis) :=
  if v.1 i then 1-P.pos v.2 i/L i else P.pos v.2 i/L i

def stencil (P : Plan m) (L : Period) (F : Fin n → Vertex × Fin m) : Samples n :=
  (L,fun j => posAt P L (F j))

lemma Inside.distinct (h : Inside P L) (v u : Vertex × Fin m) (i : Axis) (z : ℤ)
    (e : posAt P L v i - posAt P L u i = (z:ℝ)) :
    v.1 i = u.1 i ∧ P.pos v.2 i = P.pos u.2 i := by
  have x := h.1 i
  have d (j) : 0 < P.pos j i/L i ∧ P.pos j i/L i < 1/2 :=
    ⟨div_pos (h.2.2 j i).1 x,(div_lt_iff₀ x).mpr (by linarith [(h.2.2 j i).2])⟩
  have a := d v.2
  have b := d u.2
  unfold posAt at e
  have t : (-1:ℝ) < z ∧ (z:ℝ) < 1 := by
    split_ifs at e <;> constructor <;> linarith
  have r : -1 < z ∧ z < 1 := by exact_mod_cast t
  rw [show z=0 by omega,Int.cast_zero] at e
  cases p : v.1 i <;> cases q : u.1 i <;> simp only [p,q,if_true,Bool.false_eq_true,if_false] at e
  all_goals first | exact ⟨rfl,(div_left_inj' x.ne').mp (by linarith)⟩ | exfalso; linarith

lemma stencil_ok (h : Inside P L) (f : Function.Injective F) : stencil P L F ∈ separated n := by
  refine ⟨h.1,fun j k v => ?_⟩
  by_contra! t
  have u (i) : (F j).1 i = (F k).1 i ∧ P.pos (F j).2 i = P.pos (F k).2 i := by
    obtain ⟨z,e⟩ := t i
    exact h.distinct _ _ _ z e
  exact v (f (Prod.ext (funext fun i => (u i).1) (h.2.1 (funext fun i => (u i).2))))

#print axioms inside
#print axioms Inside.distinct
#print axioms stencil_ok

end YMCS.Marked.InfiniteBox
