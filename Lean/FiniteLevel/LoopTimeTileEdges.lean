import LoopTimeBarLinear
/-!
# Transport and endpoints along full straight lattice runs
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

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

def reach (i : Axis) (x : Site N) (n : ℕ) := x + n • Pi.single i 1
def run (i : Axis) (U : Field N) (x : Site N) (n : ℕ) :=
  (links U).along x (forward i n)

lemma at_end (i : Axis) (U : Field N) (x : Site N) (n : ℕ) :
    (links U).endAt x (forward i n) = reach i x n := by
  rw [Links.endAt,forward_shift];rfl

lemma plus (i : Axis) (x : Site N) (n : ℕ) :
    reach i x (n+1) = reach i (Torus.step x i) n := by
  unfold reach Torus.step
  rw [succ_nsmul]
  abel

lemma reach_zero (i : Axis) (x : Site N) : reach i x 0 = x := by simp [reach]

lemma commute (i j : Axis) (x : Site N) (n m : ℕ) :
    reach i (reach j x m) n = reach j (reach i x n) m := by unfold reach;abel

lemma step_reach (i j : Axis) (x : Site N) (m : ℕ) :
    Torus.step (reach j x m) i = reach j (Torus.step x i) m := by unfold reach Torus.step;abel

lemma run_zero (i : Axis) (U : Field N) (x : Site N) : run i U x 0 = 1 := rfl

lemma succ (i : Axis) (U : Field N) (x : Site N) (n : ℕ) :
    run i U x (n+1) = U (x,i) * run i U (Torus.step x i) n := by
  rw [run,forward,List.replicate_succ,Links.along]
  rfl

lemma back (i : Axis) (U : Field N) (x : Site N) (n : ℕ) :
    (links U).along (reach i x n) (List.replicate n (i,true)) = (run i U x n)⁻¹ ∧
      (links U).endAt (reach i x n) (List.replicate n (i,true)) = x := by
  have h := (links U).reverse_along x (forward i n)
  have q : (links U).backward (forward i n) = List.replicate n (i,true) := by
    simp [Links.backward,forward,links]
  rw [q,at_end] at h
  exact h

lemma rect (i j : Axis) (U : Field N) (x : Site N) (n m : ℕ) :
    (rectangle x i j n m).hol U =
      run i U x n * run j U (reach i x n) m * (run i U (reach j x m) n)⁻¹ *
        (run j U x m)⁻¹ := by
  simp only [Contour.hol,rectangle,Links.join,Contour.endpoint,at_end]
  rw [commute j i,(back i U (reach j x m) n).1,(back i U (reach j x m) n).2,
    (back j U x m).1]
  rfl

end Tile

#print axioms Tile.at_end
#print axioms Tile.plus
#print axioms Tile.reach_zero
#print axioms Tile.commute
#print axioms Tile.step_reach
#print axioms Tile.run_zero
#print axioms Tile.succ
#print axioms Tile.back
#print axioms Tile.rect

end YMCS.Torus.WilsonLoop.Time
