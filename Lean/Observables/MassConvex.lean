import MassForm

/-!
# Log convexity by the discriminant of the singleton form
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

lemma form_quadratic (A : CommonTime.Flow E) (x y : E) (t : ℝ) :
    0 ≤ form A (A.T (1+1) x) (A.T (1+1) y)*(t*t) +
      (2*form A (A.T 1 x) (A.T 1 y))*t + form A x y := by
  have a := form_nn A (x + (t:ℂ) • A.T (1+1) x) (y + (t:ℂ) • A.T (1+1) y)
  have e : A.T 1 (A.T (1+1) x) = A.T (1+1) (A.T 1 x) := by
    rw [← A.law,← A.law,add_comm]
  rw [form,map_add,map_smul,e,stretch,stretch,stretch] at a
  unfold form
  rw [e]
  linarith only [a]

lemma form_mid (A : CommonTime.Flow E) (x y : E) :
    form A (A.T 1 x) (A.T 1 y)^2 ≤ form A x y * form A (A.T (1+1) x) (A.T (1+1) y) := by
  have a := discrim_le_zero (form_quadratic A x y)
  unfold discrim at a
  linarith only [a]

theorem orbit_curve (g : Theory l A φ) (x y : E) (h : 0 < form A x y) :
    Curve (orbit A x y) := by
  refine ⟨orbit_pos g x y h,fun n => ?_⟩
  have a := form_mid A (A.T n x) (A.T n y)
  have b : (↑(n+1:ℕ):ℝ≥0) = 1+n := by push_cast;rw [add_comm]
  have c : (↑(n+2:ℕ):ℝ≥0) = 1+1+n := by push_cast; rw [add_comm,one_add_one_eq_two]
  simp only [orbit,b,c]
  simp only [← A.law] at a
  exact a

#print axioms form_quadratic
#print axioms form_mid
#print axioms orbit_curve

end YMCS.Marked.InfiniteBox.Mass
