import HorizonEntries

/-!
# Weak convergence of the spatial translations to the stationary projection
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

omit [CompleteSpace E] in
lemma flip_zero {x : E} {f : ι → E}
    (h : Tendsto (fun i => ⟪x,f i⟫_ℂ) J (𝓝 0)) :
    Tendsto (fun i => ⟪f i,x⟫_ℂ) J (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_zero_iff_norm_tendsto_zero.mp h).congr
    fun _ => norm_inner_symm _ _)

theorem escape (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : Tendsto (fun i => ‖flat (γ i)‖) J atTop) (x y : E) :
    Tendsto (fun i => ⟪U (γ i) x-vacuumPart A x,y⟫_ℂ) J (𝓝 0) := by
  refine extend_zero (D:=fun i w => ⟪U (γ i) x-vacuumPart A x,w⟫_ℂ)
    g.products ?_ ?_ (show 0 < 2*‖x‖+1 by positivity) ?_
    (fun j => flip_zero (f:=fun i => U (γ i) x-vacuumPart A x) (escape_vector s h g a x j)) y
  · intro i z w
    rw [_root_.inner_add_right]
  · intro i c w
    rw [inner_smul_right,smul_eq_mul]
  intro i w
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add (h.bound _ _) (vac_bound A _)).trans
    (by rw [two_mul];exact le_add_of_nonneg_right zero_le_one))

theorem mixing (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : Tendsto (fun i => ‖flat (γ i)‖) J atTop) (x y : E) :
    Tendsto (fun i => ⟪y,U (γ i) x⟫_ℂ) J (𝓝 ⟪y,vacuumPart A x⟫_ℂ) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have b := (escape s h g a x y).norm
  rw [norm_zero] at b
  exact b.congr fun i => by rw [← _root_.inner_sub_right,norm_inner_symm]

lemma escaping_axis (p : k ≠ 2) :
    Tendsto (fun n : ℕ => ‖flat (axis k n)‖) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R:=ℝ))
  rw [flat_axial p]
  simpa only [axial,Real.norm_eq_abs,Nat.abs_cast] using norm_le_pi_norm (axis k n) k

#print axioms flip_zero
#print axioms escape
#print axioms mixing
#print axioms escaping_axis

end YMCS.Marked.InfiniteBox.Space
