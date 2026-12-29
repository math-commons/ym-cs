import FourStripEnds

/-!
# Treating two successive strips as one fixed word with a moving time origin
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

lemma stack_upper (g : Short c x) (y : StateWord) :
    Upper (stack x.data (move y.data ((c:ℝ)/3))) := by
  have b := y.upper.move_upper ((c:ℝ)/3) (by positivity)
  have k (i j) : x.data.pos i ≠ (move y.data ((c:ℝ)/3)).pos j := by
    intro e
    have q := congrFun e 2
    simp [move,shift,clock] at q
    linarith only [q,g i,y.upper.2 j]
  constructor
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    all_goals simp only [stack,Fin.append_left,Fin.append_right]
    · exact fun e => congrArg _ (x.upper.1 e)
    · exact fun e => (k _ _ e).elim
    · exact fun e => (k _ _ e.symm).elim
    exact fun e => congrArg _ (b.1 e)
  intro i
  induction i using Fin.addCases with
  | left j => simpa only [stack,Fin.append_left] using x.upper.2 j
  | right j => simpa only [stack,Fin.append_right] using b.2 j

def bundle (h : Short c x) (y : StateWord) : StateWord := ⟨_,_,stack_upper h y⟩

lemma stack_move (P : Plan m) (D : Plan n) (s : ℝ) :
    move (stack P D) s = stack (move P s) (move D s) := by
  unfold move stack shift
  congr 1
  funext i
  induction i using Fin.addCases <;> simp

lemma stacked (h : Short c x) (y : StateWord) (n : ℕ) :
    placedTwo (3*n) (low c n) x y = move (bundle h y).data n := by
  change _ = move (stack x.data (move y.data ((c:ℝ)/3))) n
  rw [stack_move,move_add,placedTwo]
  unfold low
  push_cast
  rw [show 3*(n:ℝ)/3 = n by ring,show (3*(n:ℝ)+c)/3 = c/3+n by ring]

lemma big_side (n : ℕ) : (large n:ℝ)/3 = halfLength n := by
  unfold large halfLength
  push_cast
  ring

lemma cleared (h : Short c x) (y : StateWord) :
    ∀ᶠ n in atTop, Fits (placedTwo (3*n) (low c n) x y) ((large n:ℝ)/3) := by
  filter_upwards [Crossing.fit (bundle h y)] with n k
  rw [stacked h,big_side]
  simpa only [advance,bundle,NNReal.coe_natCast] using k n (by omega)

theorem clean (h : ∀ i, Short c (W i)) (g : ∀ i, Short c (Z i)) :
    ∀ᶠ n in atTop, Clean (large n) (3*n) (low c n) W Z := by
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((cleared (g i.2) (W i.1)).and (cleared (h j.1) (Z j.2))).mono fun _ p =>
      p.1.clear p.2

#print axioms stack_upper
#print axioms stack_move
#print axioms stacked
#print axioms big_side
#print axioms cleared
#print axioms clean

end YMCS.Marked.InfiniteBox.FourStrip
