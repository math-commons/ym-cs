import RayInfrared

/-!
# Bounded vertical norms at short distance force both parity partners to vanish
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
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

lemma Twist.cost (w : Twist l p₀ b₁ p₁ b₂) (g : Theory l A φ)
    (a : 0 < t₂) (b : t₂ ≤ t₃) (c : 0 < t₄) :
    ray l p₀ t₃ + overlap l p₀ b₁ t₄ t₃ + overlap l p₁ b₂ t₂ t₄ ≤ ray l p₀ t₂ := by
  have y := (abs_le.mp (overlap_loss g p₀ b₁ t₄ a b)).2
  rw [w _ _ c a] at y
  linarith only [y]

lemma Twist.ceiling (w : Twist l p₀ b₁ p₁ b₂) (g : Theory l A φ) (s : Scalar l r)
    (h : ∀ t, 0 < t → ray l p₀ t ≤ H) (a : 0 < t₃) (c : 0 < t₄) :
    ray l p₀ t₃ + overlap l p₀ b₁ t₄ t₃ + ray l p₁ t₄ ≤ H := by
  apply le_of_tendsto ((overlap_limit s g p₁ b₂ c).const_add _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a)] with t y z
  exact (w.cost g y (le_of_lt z) c).trans (h t y)

lemma Twist.halve (w : Twist l p₀ b₁ p₁ b₂) (g : Theory l A φ) (s : Scalar l r)
    (h : ∀ t, 0 < t → ray l p₀ t ≤ H) (a : 0 < t₃) : ray l p₀ t₃ ≤ H/2 := by
  have y : ray l p₀ t₃ + ray l p₀ t₃ ≤ H := by
    apply le_of_tendsto ((overlap_limit s g p₀ b₁ a).const_add _)
    filter_upwards [self_mem_nhdsWithin] with x b
    exact (le_add_of_nonneg_right (ray_nonneg l p₁ x)).trans (w.ceiling g s h a b)
  linarith only [y]

theorem Twist.bounded (w : Twist l p₀ b₁ p₁ b₂) (g : Theory l A φ) (s : Scalar l r)
    (h : ∀ t, 0 < t → ray l p₀ t ≤ H) :
    (∀ t, 0 < t → ray l p₀ t = 0) ∧ (∀ t, 0 < t → ray l p₁ t = 0) := by
  have v (n : ℕ) (t : ℝ) (a : 0 < t) : ray l p₀ t ≤ H * (1/2:ℝ)^n := by
    induction n generalizing t with
    | zero => simpa using h t a
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact w.halve g s ih a
  have z (t : ℝ) (a : 0 < t) : ray l p₀ t = 0 := by
    have d := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul H
    rw [mul_zero] at d
    exact le_antisymm (ge_of_tendsto d (Eventually.of_forall (fun n => v n t a)))
      (ray_nonneg _ _ _)
  refine ⟨z,fun x b => ?_⟩
  have d := w.ceiling g s (fun t a => (z t a).le) one_pos b
  have u := overlap_eq g p₀ b₁ x 0 one_pos
  have j := (ray_eq g p₀ b₁ 0 one_pos).symm.trans (z 1 one_pos)
  rw [sub_zero,norm_eq_zero.mp (sq_eq_zero_iff.mp j),inner_zero_left,Complex.zero_re] at u
  rw [z 1 one_pos,u,zero_add,zero_add] at d
  exact le_antisymm d (ray_nonneg _ _ _)

#print axioms Twist.cost
#print axioms Twist.ceiling
#print axioms Twist.halve
#print axioms Twist.bounded

end YMCS.Marked.InfiniteBox.Elementary
