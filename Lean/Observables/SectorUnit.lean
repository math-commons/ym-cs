import MultipleMass

/-!
# The stationary representation depends only on projection and has a unit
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

open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right adjoint_adjoint)

lemma Represents.identity (e : Represents A φ R₀) (g : Theory l A φ) (x : E) :
    R₀ (φ empty) x = x := by
  have h : R₀ (φ empty) = ContinuousLinearMap.id ℂ E := by
    apply op_ext g
    intro u v
    rw [e,← inner_conj_symm,unit_coord g,inner_conj_symm]; rfl
  rw [h];rfl

lemma Represents.reduce (e : Represents A φ R₀) (g : Theory l A φ) (b : E) :
    R₀ (vacuumPart A b) = R₀ b := by
  apply op_ext g
  intro u v
  rw [e,e]
  have x := vac_rest A b _ ((fixed_iff _).mp (form_fixed A φ u v))
  rw [_root_.inner_sub_right] at x
  exact (sub_eq_zero.mp x).symm

lemma Represents.apply_unit (e : Represents A φ R₀) (g : Theory l A φ) (b : E) :
    R₀ b (φ empty) = vacuumPart A b := by
  have a := e.unit g (vac_fixed A b)
  rwa [e.reduce g] at a

#print axioms Represents.identity
#print axioms Represents.reduce
#print axioms Represents.apply_unit

end YMCS.Marked.InfiniteBox.Multiples
