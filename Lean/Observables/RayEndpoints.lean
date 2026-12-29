import RayUltraviolet

/-!
# Divergence at zero and strict positivity at every positive time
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

theorem ray_live (g : Theory l A φ) (p : Label) (a : 0 < t₂) (b : 0 < t₃)
    (h : 0 < ray l p t₂) : 0 < ray l p t₃ := by
  rcases le_total t₃ t₂ with q|q
  · exact h.trans_le (ray_decreases g p b q)
  rw [ray_eq g p false 0 (a.trans_le q),← seated_move g p false 0 a q]
  apply sq_pos_of_pos
  rw [norm_pos_iff]
  intro e
  rw [ray_eq g p false 0 a,(flow_faithful g _ (e.trans (map_zero _).symm)),norm_zero] at h
  norm_num at h

theorem Twist.singular (w : Twist l p₀ b₁ p₁ b₂) (g : Theory l A φ) (s : Scalar l r)
    (a : 0 < t₂) (h : 0 < ray l p₀ t₂ ∨ 0 < ray l p₁ t₂) :
    Tendsto (ray l p₀) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro H
  have z : ∃ t, 0 < t ∧ H < ray l p₀ t := by
    by_contra! q
    obtain ⟨u,v⟩ := w.bounded g s q
    rw [u _ a,v _ a] at h
    simp at h
  obtain ⟨t,b,d⟩ := z
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds b)] with x e j
  exact d.le.trans (ray_decreases g p₀ e (le_of_lt j))

theorem Twist.alive (w : Twist l p₀ b₁ p₁ b₂) (g : Theory l A φ) (s : Scalar l r)
    (a : 0 < t₂) (h : 0 < ray l p₀ t₂ ∨ 0 < ray l p₁ t₂) (b : 0 < t₃) :
    0 < ray l p₀ t₃ := by
  obtain ⟨x,v,e⟩ := ((w.singular g s a h).eventually (eventually_gt_atTop 0) |>.and
    self_mem_nhdsWithin).exists
  exact ray_live g p₀ e b v

#print axioms ray_live
#print axioms Twist.singular
#print axioms Twist.alive

end YMCS.Marked.InfiniteBox.Elementary
