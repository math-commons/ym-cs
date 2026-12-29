import FourStripFixed

/-!
# A half-period turn for unequal reflected words on a rectangular torus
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

lemma wound {Q : Plan m} (g : Clear Q L) (b : Fin m → Axis → ℤ)
    (e : ∀ j i, Q.pos j i = P.pos j i + (b j i:ℝ)*L i) : Clear P L := by
  refine ⟨g.1,fun x y v => ?_⟩
  obtain ⟨i,f⟩ := g.2 x y v
  refine ⟨i,fun z a => f (z+b x i-b y i) ?_⟩
  change P.pos x i / L i - P.pos y i / L i = (z:ℝ) at a
  change Q.pos x i / L i - Q.pos y i / L i = _
  have u : 0 < L i := g.1 i
  rw [e,e,add_div,add_div,mul_div_cancel_right₀ _ u.ne',mul_div_cancel_right₀ _ u.ne']
  push_cast
  linarith only [a]

lemma turn (l : ℕ) {s b : ℝ} (e : L 2 = 2*(s+b))
    (h : Clear (pair (move P (-b)) (move D (-b))) L) :
    Clear (pair (move P s) (move D s)) L ∧
    physical l (pair (move P s) (move D s)) L =
      physical l (pair (move P (-b)) (move D (-b))) L := by
  let k := Fin.append (fun _ : Fin m => fun _ : Axis => (0:ℤ))
    (fun _ : Fin n => fun i : Axis => if i=2 then (1:ℤ) else 0)
  let X := shift (pair (move P s) (move D s)) (clock (-(s+b)))
  have z (j i) : (pair (move P (-b)) (move D (-b))).pos j i = X.pos j i + (k j i:ℝ)*L i := by
    induction j using Fin.addCases <;> by_cases t : i = 2 <;>
      simp [X,pair,move,shift,k,clock,negateTime,t,e] <;> ring
  have p := wound h k z
  have q := (shift_clear ..).mp p
  exact ⟨q,(translation l q _).trans (periodic l p h rfl k z)⟩

lemma past (e : Short c x) (g : Short c y) :
    Function.Injective (pair (move x.data (-((c:ℝ)/3))) (move y.data (-((c:ℝ)/3)))).pos := by
  let P := move x.data (-((c:ℝ)/3))
  let Q := move y.data (-((c:ℝ)/3))
  have i : Function.Injective P.pos := fun _ _ z =>
    x.upper.1 (funext fun k => add_right_cancel (congrFun z k))
  have j : Function.Injective Q.pos := fun _ _ z =>
    y.upper.1 (funext fun k => add_right_cancel (congrFun z k))
  have d (a b) : P.pos a ≠ negateTime (Q.pos b) := by
    intro u
    have k := congrFun u 2
    simp [P,Q,move,shift,clock,negateTime] at k
    linarith only [e a,g b,k]
  intro a b
  induction a using Fin.addCases <;> induction b using Fin.addCases
  all_goals simp only [pair,Fin.append_left,Fin.append_right,Function.comp_apply]
  · exact fun z => congrArg _ (i z)
  · exact fun z => (d _ _ z).elim
  · exact fun z => (d _ _ z.symm).elim
  exact fun z => congrArg _ (j (negate_inj z))

#print axioms wound
#print axioms turn
#print axioms past

end YMCS.Marked.InfiniteBox.FourStrip
