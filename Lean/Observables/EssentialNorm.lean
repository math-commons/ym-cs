import EssentialOrbit

/-!
# The stationary projection realizes the distance to compact operators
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

lemma compact_bound (s : Scalar l r) (g : Theory l A φ) (p : IsCompactOperator K₀)
    (t : ℝ≥0) (x : E) (e : excited A x) :
    ‖A.T t x‖ ≤ ‖A.T t-K₀‖ * ‖x‖ := by
  obtain ⟨U,h⟩ := action g.products
  obtain ⟨f,_,v⟩ := loses s h g p x e
  have u := v.norm.const_add (‖A.T t-K₀‖*‖x‖)
  rw [norm_zero,add_zero] at u
  refine ge_of_tendsto u (.of_forall fun n => ?_)
  let y := U (axis 0 (f n)) x
  have a : ‖A.T t y‖ = ‖A.T t x‖ := by
    unfold y
    rw [← h.time g,h.norm g.products]
  have b : ‖y‖ = ‖x‖ := h.norm g.products _ _
  have d := (A.T t-K₀).le_opNorm y
  rw [sub_apply,b] at d
  exact a.ge.trans ((norm_le_norm_sub_add _ (K₀ y)).trans (add_le_add d le_rfl))

lemma remove (A : CommonTime.Flow E) (t : ℝ≥0) (x : E) :
    (A.T t-vacuumPart A) x = A.T t (x-vacuumPart A x) := by
  rw [sub_apply,map_sub,vac_fixed A x t]

theorem least (s : Scalar l r) (g : Theory l A φ) (p : IsCompactOperator K₀) (t : ℝ≥0) :
    ‖A.T t-vacuumPart A‖ ≤ ‖A.T t-K₀‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [remove]
  exact (compact_bound s g p t _ (vac_rest A x)).trans
    (mul_le_mul_of_nonneg_left (rest_norm A x) (norm_nonneg _))

lemma decay_upper (h : Gap A μ) (t : ℝ≥0) :
    ‖A.T t-vacuumPart A‖ ≤ exp (-(t:ℝ)*μ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le fun x => ?_
  rw [sub_apply]
  exact (vac_decay h x t).trans (mul_le_mul_of_nonneg_left (rest_norm A x) (exp_pos _).le)

#print axioms compact_bound
#print axioms remove
#print axioms least
#print axioms decay_upper

end YMCS.Marked.InfiniteBox.Space
