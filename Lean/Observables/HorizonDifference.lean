import HorizonLimit

/-!
# Spatial differences become weakly invisible in any test by a word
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

variable [CompleteSpace E]

lemma weak_word (h : Action φ U) (g : Theory l A φ) (v : 0 < μ)
    (q : Gap A μ) (i : k ≠ 2) (x y : StateWord) (b : ℝ) :
    Tendsto (fun t => ⟪φ y,U (axis k t) (U (axis k b) (φ x)-φ x)⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨z,a⟩ := spatial_limit h g v q i x y
  have r : Tendsto (fun t : ℝ => t+b) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (m-b)] with t w
    linarith
  have s := (a.comp r).sub a
  rw [sub_self] at s
  exact s.congr fun t => by
    rw [map_sub,_root_.inner_sub_right,← h.add g.products,← axial_add];rfl

theorem weak_difference (h : Action φ U) (g : Theory l A φ) (v : 0 < μ)
    (q : Gap A μ) (i : k ≠ 2) (x : E) (y : StateWord) (b : ℝ) :
    Tendsto (fun t => ⟪φ y,U (axis k t) (U (axis k b) x-x)⟫_ℂ) atTop (𝓝 0) := by
  refine extend_zero (D:=fun t w => ⟪φ y,U (axis k t) (U (axis k b) w-w)⟫_ℂ)
    g.products ?_ ?_ (show 0 < 2*‖φ y‖+1 by positivity) ?_ (fun j => weak_word h g v q i j y b) x
  · intro t x y
    rw [map_add,add_sub_add_comm,map_add,_root_.inner_add_right]
  · intro t c w
    rw [map_smul,← smul_sub,map_smul,inner_smul_right,smul_eq_mul]
  intro t w
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h.norm g.products]
  have e := norm_sub_le (U (axis k b) w) w
  rw [h.norm g.products] at e
  linarith only [norm_nonneg w,mul_le_mul_of_nonneg_left e (norm_nonneg (φ y))]

omit [CompleteSpace E] in
lemma word_unique (a : Realizes l φ) (v : ∀ y, ⟪φ y,w₁⟫_ℂ = 0) : w₁ = 0 := by
  have k : innerSL ℂ w₁ = 0 := by
    apply ContinuousLinearMap.ext_on a.dense
    rintro _ ⟨j,rfl⟩
    exact inner_eq_zero_symm.mp (v j)
  exact inner_self_eq_zero.mp (show ⟪w₁,w₁⟫_ℂ = 0 by
    rw [← innerSL_apply_apply,k];rfl)

#print axioms weak_word
#print axioms weak_difference
#print axioms word_unique

end YMCS.Marked.InfiniteBox.Space
