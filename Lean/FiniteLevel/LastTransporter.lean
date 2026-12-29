import SpatialDrift
/-!
# Closing link and Wilson polynomial on the discrete cylinder
An arbitrary integral displacement acts only at the final hop. The link
there is multiplied on the right by the inverse site permutation.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Board
open Matrix MeasureTheory WilsonSlice Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]
open Transport
variable {d : Steps S} {p : Equiv.Perm S}

open Torus.Bridge.Strip Momentum TimeCycle
variable {q n r j : ℕ} {β : ℝ} {F : AllMat (Row S) → Mat J}
  (w : Drift d q) (m : ℤ)

abbrev Ribbon (S : Type) (n : ℕ) := Orbit (Links S) (Line S) n

def boundary (i : Fin (n+1)) :=
  if i = Fin.last n then w.map m else Equiv.refl S

def nextLinks (a : Ribbon S n) (i : Fin (n+1)) :=
  pull (boundary w m i).symm (a.1 (finRotate _ i))

def transporter (a : Ribbon S n) (i : Fin (n+1)) :=
  colour (a.2 i) * (perm (boundary w m i))ᴴ

def tileWeight (β : ℝ) (j : ℕ) (a : Ribbon S n) (i : Fin (n+1)) : ℂ :=
  tile d β j (nextLinks w m a i) (a.1 i) (a.2 i) * (area d β j (a.1 i):ℂ)

def timeDirac (a : Ribbon S n) :=
  GaugeTime.dirac (fun i => pivot d (a.1 i)) (fun i => coupling d (a.1 i))
    (transporter w m a)

lemma special_colour (v : Line S) : Special (colour v) := by
  have h := LatticeTrace.temporal (fun x => (v x).val) (fun x => colour_data _)
  exact ⟨h.1,h.2.1,h.2.2⟩

lemma transporter_special (a : Ribbon S n) (i : Fin (n+1)) :
    Special (transporter w m a i) :=
  (special_colour _).prod (perm_special _).adj

theorem trace_formula (a : Ribbon S n) :
    (timeDirac w m a).det =
      Matrix.trace (product (fun i => turn (transporter w m a i) * slice d (a.1 i))) := by
  have e : Even (Fintype.card (Row S)) := by
    unfold Row Color
    rw [Fintype.card_prod,Fintype.card_fin]
    exact even_two.mul_right _
  have p := transporter_special w m a
  unfold timeDirac slice product
  rw [Torus.Bridge.thermal]
  exact WholeTrace.identity _ _ _ e (fun i => (p i).det) (fun i => (p i).left)
    (fun i => (p i).right) (fun i => pivot_pos _ _)

theorem end_formula (b : 0 ≤ β) (f : Amplifies (fun z => z^r) F)
    (a : Ribbon S n) (i : Fin (n+1)) :
    endStep (w.action f) m (model d b j f) a i * (model d b j f).M (a.1 i) =
      tileWeight w m β j a i • F (turn (transporter w m a i) * slice d (a.1 i)) := by
  by_cases h : i = Fin.last n
  · subst i
    rw [endStep,if_pos rfl,Matrix.mul_assoc,model_step]
    simp only [Drift.action,Drift.negative,tileWeight,nextLinks,transporter,boundary,
      if_true,finRotate_last,turn_multiply,Matrix.mul_smul,← f.send,Matrix.mul_assoc]
  rw [endStep,if_neg h,model_step,tileWeight,nextLinks,transporter,boundary,if_neg h,
    perm_zero,conjTranspose_one,Matrix.mul_one]
  rfl

end Board

#print axioms Board.special_colour
#print axioms Board.transporter_special
#print axioms Board.trace_formula
#print axioms Board.end_formula

end FiveBox
end YMCS.Marked.FiniteLevel
