import MultipleOperator

/-!
# Moving time between the two slots of a stationary pair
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

lemma slide (P : Plan m) (D : Plan n) (s : ℝ) :
    move (pair P (move D s)) s = pair (move P s) D := by
  unfold pair move shift
  congr 1
  funext i j
  induction i using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,Function.comp_apply,negateTime,clock]
  split <;> ring

lemma profile_shift (g : Theory l A φ) (x y : StateWord) (t : ℝ≥0) :
    profile A φ (advance x t) y = profile A φ x (advance y t) := by
  obtain ⟨c,i,a,b⟩ := common y (advance y t)
  rw [profile_band g i _ a,profile_band g i _ b,FourStrip.band,FourStrip.band]
  refine congrArg (InfiniteBox.sign y.data • ·) ?_
  apply stationary_word (u:=0) (v:=t) g
  simp only [panel,NNReal.coe_zero,move_zero,advance,move_add]
  rw [add_comm _ (t:ℝ),← move_add,slide]
  exact FourStrip.Rel.refl _

lemma form_shift (g : Theory l A φ) (u v : Packet) (t : ℝ≥0) :
    form A φ (wait t u) v = form A φ u (wait t v) := by
  induction u with
  | plus _ _ i j =>
    unfold wait at *
    rw [flatMap,add_left,add_left,i,j]
  | weight _ _ i =>
    unfold wait at *
    rw [flatMap,scale_left,scale_left,i]
  | atom x =>
    induction v with
    | atom y =>
      change form A φ (.atom _) (.atom _) = form A φ (.atom _) (.atom _)
      rw [atom,atom,profile_shift g]
    | plus _ _ i j =>
      unfold wait at *
      rw [flatMap.eq_2,add_right,add_right,i,j]
    | weight _ _ i =>
      unfold wait at *
      rw [flatMap.eq_3,scale_right,scale_right,i]

lemma Represents.commutes (e : Represents A φ R₀) (g : Theory l A φ) (b : E)
    (t : ℝ≥0) (x : E) : A.T t (R₀ b x) = R₀ b (A.T t x) := by
  have h : (A.T t).comp (R₀ b) = (R₀ b).comp (A.T t) := by
    apply op_ext g
    intro u v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← A.symm,
      ← shift_run g,← shift_run g,e,e,form_shift g]
  exact DFunLike.congr_fun h x

lemma Represents.fixed (e : Represents A φ R₀) (g : Theory l A φ) (b : E)
    (h : invariant A v₀) : invariant A (R₀ b v₀) := fun t => by
  rw [e.commutes g,h t]

lemma Represents.unit (e : Represents A φ R₀) (g : Theory l A φ) (h : invariant A b₀) :
    R₀ b₀ (φ empty) = b₀ := by
  apply test_ext g
  intro w
  change ⟪run φ (.atom w),R₀ b₀ (run φ rightUnit)⟫_ℂ = _
  rw [e,at_unit g,run]
  have v := vac_rest A (φ w) _ h
  rw [_root_.inner_sub_right] at v
  rw [← inner_conj_symm,← sub_eq_zero.mp v,inner_conj_symm]

#print axioms slide
#print axioms profile_shift
#print axioms form_shift
#print axioms Represents.commutes
#print axioms Represents.fixed
#print axioms Represents.unit

end YMCS.Marked.InfiniteBox.Multiples
