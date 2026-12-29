import ElementaryHorizontal

/-!
# Rotating a horizontal pair into a vertical reflected norm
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
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}

def upright (p : Label) (t : ℝ) :=
  pair (atom p (clock t)) (atom p (clock t))

lemma horizontal_turn (p : Label) (x y : ℝ) :
    shift (spin (horizontal p x y 0)) (clock (-(x+y))) =
      upright (backLabel p) (x-y) := by
  unfold horizontal upright spin shift pair
  dsimp only
  refine congrArg₂ Plan.mk ?_ ?_
  · funext i
    induction i using Fin.addCases <;> simp only [Function.comp_apply,atom,
      Fin.append_left,Fin.append_right]
  funext i j
  induction i using Fin.addCases
  · simp only [Fin.append_left,atom]
    fin_cases j
    · exact zero_add (0:ℝ)
    · exact zero_add (0:ℝ)
    change 2*x+ -(x+y) = x-y
    ring
  simp only [Fin.append_right,atom,Function.comp_apply]
  fin_cases j
  · exact zero_add (0:ℝ)
  · change -(0:ℝ)+0 = 0
    ring
  change 2*y+ -(x+y) = -(x-y)
  ring

theorem Still.pivot (h : Still l p₀) (g : Theory l A φ) (s : Scalar l r) (q : Y₀ < X₀) :
    plane l (horizontal p₀ X₀ Y₀ 1) = plane l (upright (backLabel p₀) (X₀-Y₀)) := by
  have a := horizontal_inj p₀ 0 q
  rw [h.at_zero_height g s q,← rotate_plane l a,
    plane_translate l (spin_inj a) (clock (-(X₀+Y₀))),horizontal_turn]

lemma norm_pair (g : Theory l A φ) (x y : StateWord) :
    ‖⟪φ y,φ x⟫_ℂ‖ = ‖plane l (pair x.data y.data)‖ := by
  rw [g.products.inner,kernel,gram,norm_mul,FiniteRead.parity_unit,one_mul]

lemma norm_point (g : Theory l A φ) (x : StateWord) :
    ‖φ x‖^2 = ‖plane l (pair x.data x.data)‖ := by
  rw [← norm_pair g x x,inner_self_eq_norm_sq_to_K]
  simp

lemma norm_line (g : Theory l A φ) (p : Label) (x : ℝ) :
    ‖φ (linePoint p x)‖^2 = ‖φ (onePoint p)‖^2 := by
  have a : 0 < spot x 1 2 := one_pos
  have b : 0 < clock 1 2 := by rw [clock_two];norm_num
  have q := same_height l p a b (by rfl) 0
  simp only [response,Nat.cast_zero,← g.products.inner,← g.shifts.2,A.start,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] at q
  exact q

#print axioms horizontal_turn
#print axioms Still.pivot
#print axioms norm_pair
#print axioms norm_point
#print axioms norm_line

end YMCS.Marked.InfiniteBox.Elementary
