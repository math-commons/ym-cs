import EssentialNorm

/-!
# A bound at one positive time suffices up to a constant for every time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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

variable [CompleteSpace E] {K₀ : E →L[ℂ] E}

omit [CompleteSpace E] in
lemma iterate_time (t : ℝ≥0) (b : ∀ x, excited A x → ‖A.T t x‖ ≤ exp (-(t:ℝ)*μ)*‖x‖)
    (x : E) (e : excited A x) (n : ℕ) :
    ‖A.T (n*t) x‖ ≤ exp (-(n*(t:ℝ))*μ)*‖x‖ := by
  induction n with
  | zero => simp [A.start]
  | succ n ih =>
    have h : excited A (A.T (n*t) x) := fun y f => by rw [← A.symm,f,e _ f]
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,add_comm _ t,A.law]
    refine (b _ h).trans ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc,← exp_add]
    congr 2
    ring

omit [CompleteSpace E] in
lemma between_times (t : ℝ≥0) (p : 0 < t) (v : 0 < μ)
    (b : ∀ x, excited A x → ‖A.T t x‖ ≤ exp (-(t:ℝ)*μ)*‖x‖)
    (x : E) (e : excited A x) (u : ℝ≥0) :
    ‖A.T u x‖ ≤ exp (-(u:ℝ)*μ)*(exp (t*μ)*‖x‖) := by
  have g : 0 < (t:ℝ) := p
  let n := ⌊(u:ℝ)/t⌋₊
  have y : n*(t:ℝ) ≤ (u:ℝ) :=
    (le_div_iff₀ g).mp (Nat.floor_le (by positivity : 0 ≤ (u:ℝ)/t))
  have z : (u:ℝ) < ((n:ℝ)+1)*(t:ℝ) := (div_lt_iff₀ g).mp (Nat.lt_floor_add_one _)
  have w : (n:ℝ≥0)*t ≤ u := by exact_mod_cast y
  obtain ⟨s,r⟩ := exists_add_of_le w
  have h : ‖A.T u x‖ ≤ ‖A.T (n*t) x‖ := by
    rw [r,add_comm,A.law]
    exact A.contract _ _
  refine h.trans ((iterate_time t b x e n).trans ?_)
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by linarith only [mul_lt_mul_of_pos_right z v])) (norm_nonneg _)

#print axioms iterate_time
#print axioms between_times

end YMCS.Marked.InfiniteBox.Space
