import SectorSides

/-!
# Closure under adjoints, composition and commutation of the stationary action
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
open SpectralPair (deviation)
variable {α β₀ δ ε : ℝ} {f₁ f₂ : ℕ → Packet}

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_adjoint)
local notation "starOp" => ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=E)

lemma Represents.left (e : Represents A φ R₀) (p : Scalar l r) (g : Theory l A φ)
    (a b x : E) :
    starOp (R₀ a) (R₀ b x) = R₀ (starOp (R₀ a) b) x := by
  have d : DenseRange (run φ) := run_dense g
  have i : Continuous (fun u => starOp (R₀ u)) := (starOp).continuous.comp R₀.continuous
  refine d.induction_on a (p:=fun a => starOp (R₀ a) (R₀ b x) = R₀ (starOp (R₀ a) b) x)
    (isClosed_eq ?_ ?_) ?_
  · exact i.clm_apply continuous_const
  · exact (R₀.continuous.comp (i.clm_apply continuous_const)).clm_apply continuous_const
  exact fun u => DFunLike.congr_fun (left_operator p g e b u) x

lemma Represents.star (e : Represents A φ R₀) (p : Scalar l r) (g : Theory l A φ) (a : E) :
    starOp (R₀ a) = R₀ (starOp (R₀ a) (φ empty)) := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [e.identity g] using e.left p g a (φ empty) x

lemma Represents.assoc (e : Represents A φ R₀) (p : Scalar l r) (g : Theory l A φ)
    (a b x : E) : R₀ a (R₀ b x) = R₀ (R₀ a b) x := by
  have i := e.left p g (starOp (R₀ a) (φ empty)) b x
  rwa [← e.star p g,adjoint_adjoint] at i

lemma Represents.reverse_pair (e : Represents A φ R₀) (p : Scalar l r) (g : Theory l A φ)
    (a : Packet) : starOp (R₀ (form A φ rightUnit a)) = R₀ (run φ a) := by
  rw [e.star p g]
  apply ContinuousLinearMap.ext
  intro x
  have i := DFunLike.congr_fun (right_operator p g e (φ empty) a) x
  rw [ContinuousLinearMap.comp_apply,e.identity g] at i
  exact i.symm

theorem Represents.commute (e : Represents A φ R₀) (p : Scalar l r) (g : Theory l A φ)
    (a b x : E) : R₀ b (R₀ a x) = R₀ a (R₀ b x) := by
  have d : DenseRange (run φ) := run_dense g
  refine d.induction_on a (p:=fun a => R₀ b (R₀ a x) = R₀ a (R₀ b x))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [e.assoc p g (run φ u)]
  have i := DFunLike.congr_fun (right_operator p g e b u) x
  rw [ContinuousLinearMap.comp_apply,e.reverse_pair p g] at i
  exact i

#print axioms Represents.left
#print axioms Represents.star
#print axioms Represents.assoc
#print axioms Represents.reverse_pair
#print axioms Represents.commute

end YMCS.Marked.InfiniteBox.Multiples
