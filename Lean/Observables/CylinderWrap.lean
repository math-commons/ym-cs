import CylinderHilbert

/-!
# Periodicity at the far end of a long cylinder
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
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def diagonal (S : Base) (l : ℕ) (P : Plan m) (R t : ℝ) :=
  (sign P * physical l (pair (move P t) (move P t)) (S.period R)).re

lemma past (h : Within S P R) : Separated S.x S.y (pair (move P (-R)) (move P (-R))) := by
  let Q := move P (-R)
  have w : Separated S.x S.y Q := h.2.1.1.translate (clock (-R))
  have neg (j) : Q.pos j 2 < 0 := by
    change P.pos j 2 + -R < 0
    linarith [h.2.2 j]
  change Separated _ _ (pair Q Q)
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [pair,Fin.append_left,Fin.append_right,Function.comp_apply]
  · exact fun e => w _ _ (fun v => e (congrArg _ v))
  · intro
    rename_i i j _
    left
    simp only [negateTime,if_true]
    linarith [neg i,neg j]
  · intro
    rename_i i j _
    left
    simp only [negateTime,if_true]
    linarith [neg i,neg j]
  intro e
  rename_i i j
  rcases w i j (fun v => e (congrArg _ v)) with m|⟨k,r,s⟩
  · exact Or.inl (by simpa only [negateTime,if_true,ne_eq,neg_inj] using m)
  exact Or.inr ⟨k,r,by simpa only [negateTime,if_neg r] using s⟩

lemma wrap (l : ℕ) (P : Plan m) (R b : ℝ)
    (h : Clear (pair (move P (R-b)) (move P (R-b))) (S.period R))
    (g : Clear (pair (move P (-b)) (move P (-b))) (S.period R)) :
    diagonal S l P R (R-b) = diagonal S l P R (-b) := by
  have e := translation l h (clock (-R))
  have v := (shift_clear _ (clock (-R)) _).mpr h
  rw [balance] at e v
  let k := Fin.append (fun _ : Fin m => fun _ : Axis => (0:ℤ))
    (fun _ : Fin m => fun i : Axis => if i=2 then (1:ℤ) else 0)
  have a := periodic l v g rfl k (by
    intro j i
    induction j using Fin.addCases <;>
      simp only [pair,k,move,shift,Fin.append_left,Fin.append_right,Function.comp_apply] <;>
      by_cases t : i = 2 <;> simp [clock,Base.period,ObservationGrid.cell,negateTime,t] <;> ring)
  unfold diagonal
  rw [e,a]

#print axioms past
#print axioms wrap

end YMCS.Marked.InfiniteBox.Cylinder
