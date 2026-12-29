import HorizonMultiplicity

/-!
# Compact operators lose a subsequence of every translated excitation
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

lemma compact_projection (s : Scalar l r) (g : Theory l A φ) :
    IsCompactOperator (vacuumPart A) := by
  haveI := (g.vacuum_dimension s).1
  have u : IsCompactOperator (@id (fixedSpace A)) := isCompactOperator_id
  exact (u.comp_clm (fixedSpace A).orthogonalProjectionOnto).clm_comp (fixedSpace A).subtypeL

lemma rest_norm (A : CommonTime.Flow E) (x : E) : ‖x-vacuumPart A x‖ ≤ ‖x‖ := by
  have v := vac_rest A x _ (vac_fixed A x)
  have p := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ v
  rw [add_sub_cancel] at p
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [p,sq_nonneg ‖vacuumPart A x‖]

theorem loses (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (p : IsCompactOperator K₀) (x : E) (e : excited A x) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun n => K₀ (U (axis 0 (f n)) x)) atTop (𝓝 0) := by
  have c := IsCompactOperator.isCompact_closure_image_closedBall (f:=K₀.toLinearMap) p ‖x‖
  obtain ⟨y,_,f,i,t⟩ := c.tendsto_subseq (x:=fun n : ℕ => K₀ (U (axis 0 n) x)) (fun n =>
    subset_closure ⟨U (axis 0 n) x,by
      rw [Metric.mem_closedBall,dist_zero_right];exact h.bound _ _,rfl⟩)
  have w := mixing s h g (γ:=fun n : ℕ => axis 0 n) (escaping_axis (by decide : (0:Axis) ≠ 2))
    x (ContinuousLinearMap.adjoint K₀ y)
  rw [vac_null e,inner_zero_right] at w
  have o : ⟪y,y⟫_ℂ = 0 := tendsto_nhds_unique ((tendsto_const_nhds (x:=y)).inner t (𝕜:=ℂ))
    ((w.comp i.tendsto_atTop).congr fun n => ContinuousLinearMap.adjoint_inner_left _ _ _)
  rw [inner_self_eq_zero.mp o] at t
  exact ⟨_,i,t⟩

#print axioms compact_projection
#print axioms rest_norm
#print axioms loses

end YMCS.Marked.InfiniteBox.Space
