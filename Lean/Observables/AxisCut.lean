import AxisMerge

/-!
# Regroup the reflected four words along any spatial displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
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

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}

variable {k : Axis} {T₀ : ℝ}

lemma pair_slide (v : k ≠ 2) (P : Plan m) (D : Plan n) (L t : ℝ) :
    stack (move (shift P (axis k L)) t) (Space.reflect (shift D (axis k L))) =
      shift (pair (move P t) D) (axis k L) := by
  unfold stack Space.reflect move pair shift
  congr 1
  funext i j
  induction i using Fin.addCases
  · simp only [Fin.append_left]
    ring
  simp only [Fin.append_right,Function.comp_apply,negateTime]
  by_cases b : j = 2
  · subst j
    simp [axis,Ne.symm v]
  simp [b]

theorem cut_along (v : k ≠ 2) {L t : ℝ}
    (h : FourStrip.Rel P (Space.joined x.data y.data (axis k L)))
    {z w : StateWord} (g : FourStrip.Rel D (Space.joined z.data w.data (axis k L))) :
    FourStrip.Rel (pair (move P t) D)
      (Space.joined (pair (move x.data t) z.data) (pair (move y.data t) w.data) (axis k L)) := by
  have r : FourStrip.Rel (pair (move P t) D)
      (stack (move (stack (shift x.data (axis k L)) y.data) t)
        (Space.reflect (stack (shift z.data (axis k L)) w.data))) :=
    (h.slide (clock t)).add g.mirror
  rw [stack_move,mirror_stack] at r
  have e := r.trans (regroup ..)
  rw [pair_slide v] at e
  exact e


omit [CompleteSpace E] in
lemma compare_entry (v : k ≠ 2) (g : Theory l A φ)
    (h : FourStrip.Rel q.data (Space.joined x.data y.data (axis k T₀)))
    (a : FourStrip.Rel z'.data (Space.joined x'.data y'.data (axis k T₀))) :
    ⟪φ z',φ q⟫_ℂ = (InfiniteBox.sign x'.data * InfiniteBox.sign y'.data) *
      Space.corr l (pair x.data x'.data) (pair y.data y'.data) (axis k T₀) := by
  have b := cut_along (t:=0) v h a
  simp only [move_zero] at b
  rw [g.products.inner,kernel,InfiniteBox.gram,a.sign_eq,show
    InfiniteBox.sign (Space.joined x'.data y'.data (axis k T₀)) =
      InfiniteBox.sign x'.data * InfiniteBox.sign y'.data from sign_stack x'.data y'.data,
    b.view (pair_inj q.upper z'.upper) l]
  rfl

#print axioms pair_slide
#print axioms cut_along
#print axioms compare_entry

end YMCS.Marked.InfiniteBox.Multiples
