import EssentialSteps
import MassJoint

/-!
# Compact correction at any one positive time characterizes the sharp rate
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
theorem gap_from_step (s : Scalar l r) (g : Theory l A φ)
    (t : ℝ≥0) (p : 0 < t) (v : 0 < μ)
    (b : ∀ x, excited A x → ‖A.T t x‖ ≤ exp (-(t:ℝ)*μ)*‖x‖) :
    Gap A μ := by
  rw [g.gap μ v,Mass.step_iff s]
  intro x
  have w : Mass.BoundedAt (curvature l x) μ := by
    let u := CommonTime.delta A (φ x)
    refine ⟨(exp (t*μ)*‖u‖)^2,fun n => ?_⟩
    have a := between_times t p v b u (CommonTime.delta_excited A (φ x)) n
    rw [NNReal.coe_natCast] at a
    rw [read_energy A g.products g.shifts,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) a 2
  by_cases h : 0 < curvature l x 0
  · have j := Mass.word_curve g h
    exact (j.step 0).mp (j.all w 0)
  have y := le_of_not_gt (fun i => h ((Mass.live_iff s x).mpr i))
  rw [at_zero A g.products g.shifts]
  exact y.trans (by positivity)

theorem compact_iff (s : Scalar l r) (g : Theory l A φ)
    (t : ℝ≥0) (p : 0 < t) (v : 0 < μ) :
    (∃ K : E →L[ℂ] E, IsCompactOperator K ∧ ‖A.T t-K‖ ≤ exp (-(t:ℝ)*μ)) ↔
      Gap A μ := by
  refine ⟨?_,fun q => ⟨_,compact_projection s g,decay_upper q t⟩⟩
  rintro ⟨K,q,b⟩
  exact gap_from_step s g t p v fun x e =>
    (compact_bound s g q t x e).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

theorem compact_threshold (s : Scalar l r) (a : Survives l) (g : Theory l A φ)
    (t : ℝ≥0) (p : 0 < t) (v : 0 < μ) :
    (∃ K : E →L[ℂ] E, IsCompactOperator K ∧ ‖A.T t-K‖ ≤ exp (-(t:ℝ)*μ)) ↔
      μ ≤ Mass.gap l := by
  rw [compact_iff s g t p v,g.gap μ v,Mass.threshold s a]

#print axioms gap_from_step
#print axioms compact_iff
#print axioms compact_threshold

end YMCS.Marked.InfiniteBox.Space
