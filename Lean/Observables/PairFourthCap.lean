import PairCornersShift

/-!
# A fourth moment from just the eight-point continuum reading
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

open Space (axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

open FourStrip (stack)
variable {i₀ j₀ : Axis} {P₀ : Plan q}

variable {R₀ : V →L[ℂ] V →L[ℂ] V}

lemma site_layers (p : Label) (a : 0 < τ) :
    Layer (reflected (probe p a)) 0 ∧ Layer (reflected (probe p a)) 1 := by
  have v := (probe p a).upper
  constructor <;> refine ⟨pair_inj v v,fun j => ?_⟩ <;>
    change Fin 2 at j <;> fin_cases j <;> rfl

lemma layout_valid (p : Label) (a : 0 < τ) (i : 0 < u) (j : 0 < v) :
    Valid (layout p τ u v) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ k => ?_⟩
  fin_cases k <;> first | exact i | exact j | exact a

theorem fourth_cap (g₀ : Stable l E n) (s : Scalar l r) (g : Theory l L φ)
    (e : Multiples.Represents L φ R₀) (p : Label)
    (a : 0 < τ) (i : 0 < u) (j : 0 < v) (h : Room (layout p τ u v) (2*n)) :
    ‖R₀ (field L φ p a) (field L φ p a)‖^2 ≤
      (exp (12*E n)*cap l (layout p τ u v) (2*n))^4 := by
  obtain ⟨x,y⟩ := site_layers p a
  apply (fourth s g e (probe p a) x y i j).trans
  rw [plane_translate l ((x.copy y (by decide) (mul_pos two_pos j)).separate (mul_pos two_pos i)) ![-u,-v,0]]
  have b := faces g₀ s (layout_valid p a i j) h cubeIndex
  have t : (univ : Finset Vertex).card = 2*4 := by rw [card_univ,vertex_count]
  rw [centered_cube,t,pow_mul,mul_pow,Real.sq_sqrt (cap_nn ..),← exp_nat_mul,
    show (2:ℕ)*(6*E n) = 12*E n by push_cast;ring] at b
  exact b

#print axioms site_layers
#print axioms layout_valid
#print axioms fourth_cap

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
