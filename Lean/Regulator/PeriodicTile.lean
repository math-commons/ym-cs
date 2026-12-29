import ParentEdge
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}


abbrev Tile (M : Shape) := Σ x : Node M, {j : Axis // j ≠ x.axis}

namespace Tile
variable (x y : Tile M)

def top (x : Tile M) := x.1.val
def i (x : Tile M) := x.1.axis
def j (x : Tile M) := x.2.val
def start (x : Tile M) := if i x < j x then down (top x) (j x) else top x
def base (x : Tile M) := down (start x) (i x)
def key (x : Tile M) := (start x, j x)
def loc (x : Tile M) := (base x, i x, j x)

lemma distinct : i x ≠ j x := x.2.property.symm

lemma step : Torus.step (base x) (i x) = start x := step_down _ _

lemma top_ne : top x (i x) ≠ 0 := x.1.nz
lemma high {k : Axis} (h : i x < k) : top x k = 0 := x.1.last h

lemma own : start x (i x) = top x (i x) := by
  unfold start
  split
  · exact other _ (distinct x).symm
  · rfl

lemma base_own : base x (i x) = top x (i x) - 1 := by rw [base,coordinate,own]

lemma start_other {k : Axis} (h : j x ≠ k) : start x k = top x k := by
  unfold start
  split
  · exact other _ h
  · rfl

lemma top_eq (a : i x = i y) (b : j x = j y) (c : start x = start y) :
    top x = top y := by
  unfold start at c
  rw [a,b] at c
  split at c
  · exact sub_left_inj.mp c
  · exact c

lemma ext (a : top x = top y) (b : j x = j y) : x = y := by
  obtain ⟨x,v⟩ := x
  obtain ⟨y,u⟩ := y
  have t : x = y := Subtype.ext a
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext b)

lemma inject : Function.Injective (loc (M := M)) := by
  intro x y e
  have g : base x = base y := congrArg Prod.fst e
  have a : i x = i y := congrArg (fun p => p.2.1) e
  have b : j x = j y := congrArg (fun p => p.2.2) e
  refine ext x y (top_eq x y a b ?_) b
  rw [← step x,← step y,g,a]

theorem count (M : Shape) :
    Fintype.card (Tile M) = 2 * Fintype.card (Node M) := by
  have e (x : Node M) : Fintype.card {j : Axis // j ≠ x.axis} = 2 := by
    rw [Fintype.card_subtype_compl (fun j => j = x.axis)]
    simp [Axis]
  rw [Fintype.card_sigma]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm]

end Tile

end
end YMCS.Torus.Vacuum.Forest
