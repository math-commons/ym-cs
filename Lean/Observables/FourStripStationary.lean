import FourStripCopies

/-!
# Stationary crossing estimate for one list and its spatial copy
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

lemma both_slide (P : Plan m) (D : Plan n) (L t : ℝ) :
    shift (pair (move P t) (move D t)) (axis 0 L) =
    pair (move (shift P (axis 0 L)) t) (move (shift D (axis 0 L)) t) := by
  unfold pair move shift
  congr 1
  funext i j
  induction i using Fin.addCases
  · simp only [Fin.append_left]
    ring
  simp only [Fin.append_right,Function.comp_apply,negateTime]
  by_cases b : j = 2
  · subst j
    simp [axis,show (2:Axis) ≠ 0 by decide]
  simp [b]
  ring

lemma copy_gram (l : ℕ) (x y : StateWord) (L t : ℝ)
    (h : Function.Injective (pair (move x.data t) (move y.data t)).pos) :
    InfiniteBox.gram l (move (copy x L).data t) (move (copy y L).data t) =
      InfiniteBox.gram l (move x.data t) (move y.data t) := by
  have e := plane_translate l h (axis 0 L)
  rw [both_slide] at e
  rw [copy_data,copy_data]
  exact congrArg (sign y.data * ·) e.symm

lemma ends_same (l : ℕ) (h : ∀ i, Short c (W i)) (L : ℝ) :
    front l (copies W L) = front l W ∧ back l c (copies W L) = back l c W := by
  constructor
  · funext i j
    have a := copy_gram l (W i) (W j) L 0 (by
      rw [move_zero,move_zero];exact pair_inj (W i).upper (W j).upper)
    rw [move_zero,move_zero,move_zero,move_zero] at a
    exact a
  funext i j
  exact copy_gram _ _ _ _ _ (past (h i) (h j))

variable [CompleteSpace E]

theorem stationary (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (g : Theory l A φ) (k : 0 < c)
    (h : ∀ i, Short c (W i)) (M : Grid m) :
    ∃ D, Test M d D (front l W) (back l c W) (front l W) (back l c W) ∧
      ∀ i j, Tendsto (fun t => table A φ k h t i j) atTop (𝓝 (D i j)) := by
  have p : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  choose D y e using two_limits p g k h
  refine ⟨D,?_,e⟩
  refine Test.limit (J:=atTop (α:=ℝ)) (D':=fun L => exchange A φ (short_copies h L) h)
    (A':=fun _ => front l W) (B':=fun _ => back l c W)
    (C':=fun _ => front l W) (F':=fun _ => back l c W)
    tendsto_const_nhds y (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)
    (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds) (.of_forall fun L => ?_)
  have u := plane_bound f a b v g k (short_copies h L) h M
  rwa [(ends_same l h L).1,(ends_same l h L).2] at u

#print axioms both_slide
#print axioms copy_gram
#print axioms ends_same
#print axioms stationary

end YMCS.Marked.InfiniteBox.FourStrip
