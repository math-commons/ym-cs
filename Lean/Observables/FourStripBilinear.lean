import FourStripReflect

/-!
# Signed pair vectors and the vacuum coordinate of a mixed transfer entry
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

variable {z' y' : StateWord} {J K : ℝ → StateWord}
  {U : Period → E →L[ℂ] E} {s₀ t₀ : ℝ≥0}

def depth (c : ℕ) : ℝ≥0 := ⟨(c:ℝ)/3,by positivity⟩

lemma buffer (k : 0 < c) (x : StateWord) (h : Short c y) (t : ℝ≥0) :
    Upper (move (pair (move x.data t) y.data) ((c:ℝ)/3)) := by
  have i := pair_inj (x.upper.move_upper _ t.2) y.upper
  refine ⟨fun _ _ e => i (add_right_cancel e),fun j => ?_⟩
  induction j using Fin.addCases with
  | left j =>
    simp only [move,shift,pair,Fin.append_left,clock,if_true]
    exact add_pos (add_pos_of_pos_of_nonneg (x.upper.2 _) t.2) (by positivity)
  | right j =>
    simp only [move,shift,pair,Fin.append_right,Function.comp_apply,clock,negateTime,if_true]
    linarith only [h j]

def panel (k : 0 < c) (x : StateWord) (h : Short c y) (t : ℝ≥0) : StateWord :=
  ⟨_,_,buffer k x h t⟩

lemma sign_panel (k : 0 < c) (x : StateWord) (h : Short c y) (t : ℝ≥0) :
    sign (panel k x h t).data = sign x.data * sign y.data := sign_stack x.data y.data

variable [CompleteSpace E]

def band (A : CommonTime.Flow E) (φ : StateWord → E) (k : 0 < c)
    (x : StateWord) (h : Short c y) (t : ℝ≥0) :=
  sign y.data • vacuumPart A (φ (panel k x h t))

theorem coordinate (g : Theory l A φ) (k : 0 < c) (x : StateWord)
    (h : Short c y) (t : ℝ≥0) :
    ⟪φ empty,band A φ k x h t⟫_ℂ = ⟪φ y,A.T t (φ x)⟫_ℂ := by
  have b := vac_rest A (φ (panel k x h t)) _ g.vacuum.2
  rw [_root_.inner_sub_right] at b
  rw [band,inner_smul_right,← sub_eq_zero.mp b,g.shifts.2,g.products.inner,g.products.inner,
    Cylinder.plane_mean]
  exact congrArg (sign y.data * ·)
    (plane_translate l (pair_inj (x.upper.move_upper _ t.2) y.upper) (clock ((c:ℝ)/3))).symm

lemma band_pair (A : CommonTime.Flow E) (φ : StateWord → E) (k : 0 < c)
    (x z : StateWord) (h : Short c y) (b : Short c y') (t : ℝ≥0) :
    ⟪band A φ k z b t,band A φ k x h t⟫_ℂ =
    (sign y.data * sign y'.data) *
      ⟪vacuumPart A (φ (panel k z b t)),vacuumPart A (φ (panel k x h t))⟫_ℂ := by
  rw [band,band,inner_smul_left,inner_smul_right,sign_real]
  ring

#print axioms buffer
#print axioms sign_panel
#print axioms coordinate
#print axioms band_pair

end YMCS.Marked.InfiniteBox.FourStrip
