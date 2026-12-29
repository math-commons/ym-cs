import ElementaryConstant
import InfiniteCloverDetection

/-!
# A nontrivial excited clover sector is detected by six fixed one-point words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {Q : Period → Period → Prop} {i₀ : Fin (n+1)} {P₀ : Plan (n+1)}
variable {V₀ W₀ : Locations (n+1)} {s₀ : ℝ}
variable {U : Locations m} {B : Finset (Fin m)} {t : ℝ}
open Function (update)

lemma Constant.static (h : Constant l) (x y : StateWord) (t : ℝ≥0) :
    kernel l (advance x t) y = kernel l x y := by
  refine congrArg (InfiniteBox.sign y.data * ·) ?_
  exact Constant.equal h (pair x.data y.data).labels
    (pair_inj (advance x t).upper y.upper) (pair_inj x.upper y.upper)

theorem Constant.no_signal (h : Constant l) : ¬ Survives l := by
  rintro ⟨x,q⟩
  simp only [curvature,response,h.static] at q
  linarith

theorem constant_iff (s : Scalar l r) : Constant l ↔ ¬ Survives l := by
  refine ⟨fun h => h.no_signal,fun v => Quiet.constant ?_ s⟩
  exact fun p => le_of_not_gt fun e => v ⟨onePoint p,e⟩

theorem six_iff (s : Scalar l r) :
    Survives l ↔ ∃ p : Label, 0 < curvature l (onePoint p) 0 := by
  constructor
  · intro u
    by_contra! v
    exact Constant.no_signal (Quiet.constant v s) u
  rintro ⟨p,t⟩
  exact ⟨onePoint p,t⟩

theorem changes_iff (s : Scalar l r) :
    Survives l ↔ ∃ (m : ℕ) (p : Fin m → Label) (V W : Locations m),
      Function.Injective V ∧ Function.Injective W ∧ plane l ⟨p,V⟩ ≠ plane l ⟨p,W⟩ := by
  rw [← not_iff_not,← constant_iff s]
  constructor
  · rintro h ⟨_,p,_,_,a,b,q⟩
    exact q (Constant.equal h p a b)
  intro h m p V e
  exact by_contra fun q => h ⟨m,p,V,row m,e,row_inj m,q⟩

theorem six_boxes (s : Scalar l r) :
    Survives l ↔ ∃ p : Label, Detected (boxSignal l (onePoint p)) := by
  obtain ⟨μ,v,h⟩ := all_boxes s
  rw [six_iff s]
  exact exists_congr fun p => ((signal_error s h (onePoint p)).detect v).symm

#print axioms Constant.static
#print axioms Constant.no_signal
#print axioms constant_iff
#print axioms six_iff
#print axioms changes_iff
#print axioms six_boxes

end YMCS.Marked.InfiniteBox.Elementary
