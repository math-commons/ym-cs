import MassConvex

/-!
# Every common gap rate bounds the two-channel signal at its physical exponent
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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

lemma drop_inner (A : CommonTime.Flow E) (x : E) (t : ℝ≥0) :
    (⟪x,A.T (t+t) (x-A.T (1+1) x)⟫_ℂ).re =
      ‖A.T t x‖^2 - ‖A.T 1 (A.T t x)‖^2 := by
  have e : A.T t (A.T (1+1) x) = A.T (1+1) (A.T t x) := by
    rw [← A.law,← A.law,add_comm]
  rw [A.law,← A.symm,map_sub,e,_root_.inner_sub_right,Complex.sub_re,
    A.law,← A.symm 1]
  exact congrArg₂ (·-·) (inner_self_eq_norm_sq (𝕜:=ℂ) _) (inner_self_eq_norm_sq (𝕜:=ℂ) _)

lemma drop_le (q : Gap A μ) (x : E) (t : ℝ≥0) :
    ‖A.T t x‖^2 - ‖A.T 1 (A.T t x)‖^2 ≤
    exp (-(t:ℝ)*μ)^2 * (‖x‖ * ‖x-A.T (1+1) x‖) := by
  have a : excited A (x-A.T (1+1) x) := by
    intro y v
    rw [_root_.inner_sub_right,← A.symm,v,sub_self]
  rw [← drop_inner]
  refine (re_inner_le_norm (𝕜:=ℂ) x (A.T (t+t) (x-A.T (1+1) x))).trans ((mul_le_mul_of_nonneg_left (q _ a (t+t))
    (norm_nonneg x)).trans_eq ?_)
  rw [NNReal.coe_add,pow_two,← exp_add,show -((t:ℝ)+(t:ℝ))*μ = -(t:ℝ)*μ+ -(t:ℝ)*μ by ring]
  ring

theorem orbit_bound (q : Gap A μ) (x y : E) (b : excited A y) : BoundedAt (orbit A x y) μ := by
  refine ⟨‖x‖ * ‖x-A.T (1+1) x‖ + ‖y‖^2,fun n => ?_⟩
  have v := pow_le_pow_left₀ (norm_nonneg _) (q _ b n) 2
  have a := drop_le q x n
  rw [mul_pow,NNReal.coe_natCast] at v
  rw [NNReal.coe_natCast] at a
  rw [mul_add]
  exact add_le_add a v

#print axioms drop_inner
#print axioms drop_le
#print axioms orbit_bound

end YMCS.Marked.InfiniteBox.Mass
