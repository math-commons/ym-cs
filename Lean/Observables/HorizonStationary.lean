import HorizonCompact

/-!
# Every time-invariant state is independent of spatial translation at every thermal rank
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

def Rigid (A : CommonTime.Flow E) (U : Period → E →L[ℂ] E) :=
  ∀ x, invariant A x → ∀ u, U u x = x

variable [CompleteSpace E]

theorem stationary (s : Scalar l r) (h : Action φ U) (g : Theory l A φ) : Rigid A U := by
  obtain ⟨_,μ,v,t⟩ := scalar_gap s
  intro x b u
  have e : flat u = flat (axis 0 (u 0) + axis 1 (u 1)) := by
    funext i
    fin_cases i <;> norm_num [flat,axis]
    exact fun w => (w rfl).elim
  rw [h.same g.products e,h.add g.products,
    fixed_axis s h g v (t g) (by decide : (1:Axis) ≠ 2) x b,
    fixed_axis s h g v (t g) (by decide : (0:Axis) ≠ 2) x b]

theorem translated_time (h : Action φ U) (g : Theory l A φ) (v : Rigid A U)
    (q : Gap A μ) (u : Period) (x : E) (t : ℝ≥0) :
    ‖A.T t (U u x)-vacuumPart A x‖ ≤ exp (-(t:ℝ)*μ)*‖x-vacuumPart A x‖ := by
  have w := h.norm g.products u (A.T t x - vacuumPart A x)
  rw [map_sub,h.time g,v _ (vac_fixed A x)] at w
  exact w.le.trans (vac_decay q x t)

theorem stationary_cluster (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (q : Gap A μ) (x y : E) (t : ℝ≥0) (u : Period) :
    ‖⟪y,A.T t (U u x)⟫_ℂ-⟪y,vacuumPart A x⟫_ℂ‖ ≤
      ‖y‖ * (exp (-(t:ℝ)*μ)*‖x-vacuumPart A x‖) := by
  rw [← _root_.inner_sub_right]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (translated_time h g (stationary s h g) q u x t) (norm_nonneg _))

#print axioms stationary
#print axioms translated_time
#print axioms stationary_cluster

end YMCS.Marked.InfiniteBox.Space
