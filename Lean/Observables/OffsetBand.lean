import OffsetRecover
import EnergyMoment

/-!
# Closed subspaces defined by exponential power bounds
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

open Doubling (Controlled Symmetric)
variable {R : E →L[ℂ] E}

def band (R : E →L[ℂ] E) (C : ℝ) : Submodule ℂ E where
  carrier := {x | Controlled R C x}
  zero_mem' := ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro x y ⟨X,p,b⟩ ⟨Y,q,t⟩
    refine ⟨X+Y,add_nonneg p q,fun n => ?_⟩
    rw [map_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (b n) (t n))
  smul_mem' := by
    rintro z x ⟨X,p,b⟩
    refine ⟨‖z‖*X,by positivity,fun n => ?_⟩
    rw [map_smul,norm_smul,mul_left_comm _ ‖z‖]
    exact mul_le_mul_of_nonneg_left (b n) (norm_nonneg _)

lemma power_bound (q : Symmetric R) (p : 0 ≤ C) (x : E) :
    Controlled R C x ↔ ∀ n : ℕ, ‖(R^n) x‖ ≤ C^n * ‖x‖ := by
  refine ⟨fun ⟨D,a,b⟩ n => ?_,fun b => ⟨‖x‖,norm_nonneg _,b⟩⟩
  have t : Controlled (R^n) (C^n) x := by
    refine ⟨D,a,fun k => ?_⟩
    rw [← pow_mul,← pow_mul]
    exact b _
  exact t.bound (q.move n) (pow_nonneg p _)

lemma band_closed (q : Symmetric R) (p : 0 ≤ C) : IsClosed (band R C : Set E) := by
  have e : (band R C : Set E) =
      ⋂ n : ℕ, {x : E | ‖(R^n) x‖ ≤ C^n * ‖x‖} := by
    ext x
    rw [Set.mem_iInter]
    exact power_bound q p x
  rw [e]
  exact isClosed_iInter (fun n =>
    isClosed_le (R^n).continuous.norm (continuous_const.mul continuous_norm))

lemma band_stable (h : Action φ U) (g : Theory l A φ) (b : Commute R (U u)) (C : ℝ) :
    Stable U u (band R C) := by
  rintro x ⟨D,a,t⟩
  refine ⟨D,a,fun n => ?_⟩
  rw [← mul_apply_eq_comp,(b.pow_left n).eq,mul_apply_eq_comp,
    h.norm g.products]
  exact t n

#print axioms power_bound
#print axioms band_closed
#print axioms band_stable

end YMCS.Marked.InfiniteBox.Inertia.Offset
