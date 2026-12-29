import InertiaFailure

/-!
# The limiting form for widely separated copies of one word
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia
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

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

open Space Mass
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

def spread (m : ℕ) (a : ℝ) (x : E) : TableOf m :=
  fun i j => (if i = j then (a:ℂ) else 0) + ⟪x,x⟫_ℂ

lemma spread_quad (x : E) (a : ℝ) (z : Fin m → ℂ) :
    quad (spread m a x) z =
      (∑ i, ‖z i‖^2)*a + ‖∑ i, z i • x‖^2 := by
  rw [← norm_form (fun _ : Fin m => x) z]
  simp only [quad,spread,mul_add,sum_add_distrib,Complex.add_re,gramOf]
  congr 1
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re,
    Finset.sum_mul]

lemma sum_norm_pos {z : Fin m → ℂ} (e : ‖z‖ = 1) : 0 < ∑ i, ‖z i‖^2 := by
  have h : ∃ i, z i ≠ 0 := by
    by_contra! y
    have t : z = 0 := funext y
    simp [t] at e
  obtain ⟨i,t⟩ := h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,by positivity⟩

theorem strict_spread (x : E) (m : ℕ) (v : 0 < μ) (h : exp (-μ)^2 * z₁ < z₂) :
    Strict μ 0 (spread m z₁ x) (spread m z₂ x) := by
  intro b t
  rw [zero_add,spread_quad,spread_quad,mul_add]
  have a := mul_lt_mul_of_pos_left h (sum_norm_pos t)
  rw [mul_left_comm] at a
  exact add_lt_add_of_lt_of_le a (mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith))))

#print axioms spread_quad
#print axioms sum_norm_pos
#print axioms strict_spread

end YMCS.Marked.InfiniteBox.Inertia
