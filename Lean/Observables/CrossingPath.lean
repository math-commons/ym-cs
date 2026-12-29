import CrossingChord

/-!
# Two simultaneous paths of reflected vectors
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Crossing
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

def readAt (l : ℕ) (x y : StateWord) (n i j : ℕ) :=
  entry l (halfLength n) (advance x i) (advance y j)

def Matches (l : ℕ) (x y : StateWord) (n : ℕ) (u v : ℕ → E) :=
  ∀ i ≤ n, ∀ j ≤ n, ⟪v j,u i⟫_ℂ = readAt l x y n i j

abbrev WalkSpace (n : ℕ) := EuclideanSpace ℂ (Bool × Fin (n+1))

lemma paths (l : ℕ) (x y : StateWord) :
    ∀ᶠ n : ℕ in atTop, ∃ u v : ℕ → WalkSpace n,
      Matches l x x n u u ∧ Matches l y y n v v ∧ Matches l x y n u v := by
  filter_upwards [fit x,fit y] with n h k
  let W (i : Bool × Fin (n+1)) := advance (if i.1 then x else y) (i.2.val:ℝ≥0)
  have f (i) : Fits (W i).data (halfLength n) := by
    rcases i with ⟨b,j⟩
    cases b
    · exact k _ j.isLt.le
    · exact h _ j.isLt.le
  obtain ⟨v,a⟩ := entries l (by unfold halfLength; positivity) f
  let Z (b : Bool) (i : ℕ) := v (b,⟨min i n,by omega⟩)
  refine ⟨Z true,Z false,?_,?_,?_⟩
  all_goals
    intro i e j g
    unfold Z
    rw [a]
    simp only [W,readAt,min_eq_left e,min_eq_left g,↓reduceIte,Bool.false_eq_true]

lemma norm_jump {u : ℕ → E} (h : Matches l x x n u u) {j : ℕ} (g : j < n) :
    ‖u (j+1) - u j‖^2 = jump l x n j := by
  have q := h j g.le j g.le
  have a := h (j+1) g j g.le
  have b := h j g.le (j+1) g
  have c := h (j+1) g (j+1) g
  rw [← self_real,_root_.inner_sub_left,_root_.inner_sub_right,_root_.inner_sub_right,q,a,b,c]
  simp only [jump,oscillation,InfiniteBox.corr,readAt,entry,advance,Complex.sub_re,
    NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one]
  unfold InfiniteBox.sign move shift
  ring

#print axioms paths
#print axioms norm_jump

end YMCS.Marked.InfiniteBox.Crossing
