import OffsetFilter

/-!
# A two-sided spatial recurrence in a closed subspace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia.Offset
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

variable {ι : Type} {J : Filter ι} {B₀ : ι → Mesh 1}

variable {V₀ : Submodule ℂ E} {ζ : ℂ}

lemma recurrence (h : Action φ U) (g : Theory l A φ) (v : Period) (x y : E) (z : ℂ)
    (b : U v (cut U u z x) ∈ V₀) (p : y ∈ V₀ᗮ) :
    ‖⟪y,U (v+u) x⟫_ℂ‖ = ‖z‖ * ‖⟪y,U v x⟫_ℂ‖ := by
  have t := (Submodule.mem_orthogonal' V₀ y).mp p _ b
  rw [cut,map_sub,map_smul,← h.add g.products,_root_.inner_sub_right,inner_smul_right,
    sub_eq_zero] at t
  rw [t,norm_mul]

lemma upwards (h : Action φ U) (g : Theory l A φ) (v : Stable U u V₀)
    (b : cut U u ζ w₁ ∈ V₀) (p : w₂ ∈ V₀ᗮ) (a : 1 ≤ ‖ζ‖) (n : ℕ) :
    ‖⟪w₂,w₁⟫_ℂ‖ ≤ ‖⟪w₂,U (n • u) w₁⟫_ℂ‖ := by
  induction n with
  | zero => rw [zero_smul,h.zero g.products]
  | succ n ih =>
    rw [succ_nsmul,recurrence h g _ _ _ _ (stable_iterate h g v b n) p]
    exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) a)

lemma downwards (h : Action φ U) (g : Theory l A φ) (v : Stable U (-u) V₀)
    (b : cut U u ζ w₁ ∈ V₀) (p : w₂ ∈ V₀ᗮ) (a : ‖ζ‖ ≤ 1) (n : ℕ) :
    ‖⟪w₂,w₁⟫_ℂ‖ ≤ ‖⟪w₂,U (n • (-u)) w₁⟫_ℂ‖ := by
  induction n with
  | zero => rw [zero_smul,h.zero g.products]
  | succ n ih =>
    have t := recurrence h g _ _ _ _ (stable_iterate h g v b (n+1)) p
    rw [succ_nsmul,add_assoc,neg_add_cancel,add_zero] at t
    rw [succ_nsmul]
    exact ih.trans (t.trans_le (mul_le_of_le_one_left (norm_nonneg _) a))

theorem recover [CompleteSpace E] (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : 0 < ‖flat u‖) (d : excited A w₁) (v : Stable U u V₀) (t : Stable U (-u) V₀)
    (c : IsClosed (V₀ : Set E)) (z : ℂ) : cut U u z w₁ ∈ V₀ ↔ w₁ ∈ V₀ := by
  refine ⟨fun b => ?_,fun i => V₀.sub_mem (v _ i) (V₀.smul_mem _ i)⟩
  haveI : IsClosed (V₀ : Set E) := c
  haveI : CompleteSpace V₀ := IsClosed.completeSpace_coe
  apply (V₀.orthogonal_orthogonal ▸ show w₁ ∈ V₀ᗮᗮ from ?_ : w₁ ∈ V₀)
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y p
  rcases le_total 1 ‖z‖ with f|f
  · exact flat_decay s h g a d _ (upwards h g v b p f)
  exact flat_decay s h g (leaves_back a) d _ (downwards h g t b p f)

#print axioms recurrence
#print axioms upwards
#print axioms downwards
#print axioms recover

end YMCS.Marked.InfiniteBox.Inertia.Offset
