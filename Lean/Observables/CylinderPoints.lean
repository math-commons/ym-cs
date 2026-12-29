import InfiniteCloverDetection

/-!
# Separation modulo the two spatial periods at unbounded Euclidean time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}

def Separated (X Y : ℝ) (P : Plan m) :=
  ∀ j k, j ≠ k → P.pos j 2 ≠ P.pos k 2 ∨
    ∃ i, i ≠ (2:Axis) ∧ ∀ a : ℤ,
      P.pos j i / cell 1 X Y i - P.pos k i / cell 1 X Y i ≠ (a:ℝ)

def Forward (X Y : ℝ) (P : Plan m) := Separated X Y P ∧ ∀ j, 0 < P.pos j 2

lemma Separated.inj (h : Separated X Y P) : Function.Injective P.pos := by
  intro j k e
  by_contra u
  rcases h j k u with y|⟨i,_,y⟩
  · exact y (congrFun e 2)
  exact y 0 (by simp [e])

lemma Separated.translate (h : Separated X Y P) (b : Period) : Separated X Y (shift P b) := by
  intro i j u
  rcases h i j u with v|⟨k,r,q⟩
  · exact Or.inl (fun e => v (add_right_cancel e))
  refine Or.inr ⟨k,r,fun a e => q a ?_⟩
  rw [← e]
  unfold shift
  dsimp only
  ring

lemma Separated.moved (h : Separated X Y P) : Forward X Y (shift P (offset P)) :=
  ⟨h.translate _,fun j => (InfiniteBox.moved h.inj).2 j 2⟩

lemma Forward.pair (h : Forward X Y P) (u : Forward X Y D) :
    Separated X Y (InfiniteBox.pair P D) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [InfiniteBox.pair,Fin.append_left,Fin.append_right,Function.comp_apply]
  · exact fun e => h.1 _ _ (fun v => e (congrArg _ v))
  · intro
    left
    simp only [negateTime,if_true]
    linarith [h.2 ‹Fin m›,u.2 ‹Fin n›]
  · intro
    left
    simp only [negateTime,if_true]
    linarith [h.2 ‹Fin m›,u.2 ‹Fin n›]
  intro e
  rename_i i j
  rcases u.1 i j (fun v => e (congrArg _ v)) with w|⟨k,r,s⟩
  · exact Or.inl (by simpa [negateTime] using w)
  exact Or.inr ⟨k,r,by simpa [negateTime,r] using s⟩

#print axioms Separated.inj
#print axioms Separated.translate
#print axioms Separated.moved
#print axioms Forward.pair

end YMCS.Marked.InfiniteBox.Cylinder
