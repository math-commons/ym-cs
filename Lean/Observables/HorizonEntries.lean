import HorizonConstant

/-!
# Horizontal escape and matrix coefficients of all clover words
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
variable {ι : Type} {J : Filter ι} {γ : ι → Period}

theorem word_bound (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (v : 0 < μ) (q : Gap A μ) (x y : StateWord) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ u, B ≤ ‖flat u‖ →
      ‖⟪φ y,U u (φ x)⟫_ℂ-⟪φ y,vacuumPart A (φ x)⟫_ℂ‖ ≤ C*exp (-μ*‖flat u‖) := by
  obtain ⟨z,b⟩ := uniform s h g v q x.upper.1 (reflect_inj y.upper.1)
  have w := identify g v q x y b
  obtain ⟨B,C,i,j,f⟩ := b
  refine ⟨B,C,i,j,fun u e => ?_⟩
  rw [← w,travel_entry h g,← mul_sub,norm_mul,FiniteRead.parity_unit,one_mul]
  exact f _ e

lemma escape_words (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : Tendsto (fun i => ‖flat (γ i)‖) J atTop) (x y : StateWord) :
    Tendsto (fun i => ⟪φ y,U (γ i) (φ x)-vacuumPart A (φ x)⟫_ℂ) J (𝓝 0) := by
  obtain ⟨_,_,v,t⟩ := scalar_gap s
  obtain ⟨B,C,_,_,w⟩ := word_bound s h g v (t g) x y
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ((Cylinder.exp_fades v C).comp a))
  filter_upwards [a.eventually (eventually_ge_atTop B)] with i e
  rw [_root_.inner_sub_right]
  exact w _ e

lemma escape_vector (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : Tendsto (fun i => ‖flat (γ i)‖) J atTop) (x : E) (y : StateWord) :
    Tendsto (fun i => ⟪φ y,U (γ i) x-vacuumPart A x⟫_ℂ) J (𝓝 0) := by
  refine extend_zero (D:=fun i w => ⟪φ y,U (γ i) w-vacuumPart A w⟫_ℂ)
    g.products ?_ ?_ (show 0 < 2*‖φ y‖+1 by positivity) ?_ (fun j => escape_words s h g a j y) x
  · intro i x y
    rw [map_add,map_add,add_sub_add_comm,_root_.inner_add_right]
  · intro i c w
    rw [map_smul,map_smul,← smul_sub,inner_smul_right,smul_eq_mul]
  intro i w
  refine (norm_inner_le_norm _ _).trans ?_
  have e := (norm_sub_le _ _).trans (add_le_add (h.bound (γ i) w) (vac_bound A w))
  linarith only [norm_nonneg w,mul_le_mul_of_nonneg_left e (norm_nonneg (φ y))]

#print axioms word_bound
#print axioms escape_words
#print axioms escape_vector

end YMCS.Marked.InfiniteBox.Space
