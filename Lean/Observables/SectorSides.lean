import SectorUnit

/-!
# Testing the stationary operator on either side of a separated product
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

theorem left_side (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (b : E) (a x y : Packet) :
    ⟪R₀ (run φ a) (run φ x),R₀ b (run φ y)⟫_ℂ =
      ⟪R₀ (run φ a) (form A φ x y),b⟫_ℂ := by
  have w := (Complex.continuous_conj.tendsto _).comp (weak p g e a x (R₀ b (run φ y)))
  simp only [inner_conj_symm,e.reduce g] at w
  have i := (pairs p g e a x rightUnit y).inner (tendsto_const_nhds (x:=b)) (𝕜:=ℂ)
  rw [at_unit g,e.reduce g] at i
  apply tendsto_nhds_unique w
  apply i.congr'
  filter_upwards [empty_far g y] with L h
  rw [← e,h,Function.comp_apply,inner_conj_symm]

theorem right_side (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (b : E) (a x y : Packet) :
    ⟪run φ x,R₀ b (R₀ (run φ a) (run φ y))⟫_ℂ =
      ⟪R₀ (form A φ rightUnit a) (form A φ x y),b⟫_ℂ := by
  have w := weak p g e a y (ContinuousLinearMap.adjoint (R₀ b) (run φ x))
  simp only [adjoint_inner_left,e.reduce g] at w
  have i := (pairs p g e rightUnit x a y).inner (tendsto_const_nhds (x:=b)) (𝕜:=ℂ)
  apply tendsto_nhds_unique w
  apply i.congr'
  filter_upwards [empty_far g x] with L h
  rw [← e,h]

lemma left_operator (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (b : E) (a : Packet) :
    (ContinuousLinearMap.adjoint (R₀ (run φ a))).comp (R₀ b) = R₀ ((ContinuousLinearMap.adjoint (R₀ (run φ a))) b) := by
  apply op_ext g
  intro u v
  rw [ContinuousLinearMap.comp_apply,adjoint_inner_right,e,adjoint_inner_right]
  exact left_side p g e b a u v

lemma right_operator (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (b : E) (a : Packet) :
    (R₀ b).comp (R₀ (run φ a)) = R₀ (ContinuousLinearMap.adjoint (R₀ (form A φ rightUnit a)) b) := by
  apply op_ext g
  intro u v
  rw [ContinuousLinearMap.comp_apply,e (ContinuousLinearMap.adjoint (R₀ (form A φ rightUnit a)) b),adjoint_inner_right]
  exact right_side p g e b a u v

#print axioms left_side
#print axioms right_side
#print axioms left_operator
#print axioms right_operator

end YMCS.Marked.InfiniteBox.Multiples
