import InertiaRational

/-!
# Excited word weights and the stationary background
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia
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

variable [CompleteSpace E]

def weight (A : CommonTime.Flow E) (x : E) (n : ℕ) :=
  ‖A.T n x - vacuumPart A x‖^2

lemma proj_time (A : CommonTime.Flow E) (x : E) (t : ℝ≥0) :
    vacuumPart A (A.T t x) = vacuumPart A x := by
  have b : excited A (A.T t x - x) := by
    intro y h
    rw [_root_.inner_sub_right,← A.symm,h,sub_self]
  exact sub_eq_zero.mp (by rw [← map_sub,vac_null b])

lemma entry_proj (A : CommonTime.Flow E) (x : E) (t : ℝ≥0) :
    ⟪A.T t x,vacuumPart A (A.T t x)⟫_ℂ = (‖vacuumPart A x‖^2:ℝ) := by
  have e := vac_rest A x _ (vac_fixed A x)
  rw [_root_.inner_sub_right,sub_eq_zero] at e
  rw [proj_time,A.symm,vac_fixed,← inner_conj_symm,e,inner_self_eq_norm_sq_to_K]
  simp

lemma weight_split (A : CommonTime.Flow E) (x : E) (n : ℕ) :
    ‖A.T n x‖^2 = weight A x n + ‖vacuumPart A x‖^2 := by
  have e := entry_proj A x n
  rw [proj_time] at e
  rw [weight,norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,e,Complex.ofReal_re]
  ring

lemma weight_shift (g : Theory l A φ) (x : StateWord) (i j : ℕ) :
    weight A (φ (advance x i)) j = weight A (φ x) (i+j) := by
  rw [weight,weight,← g.shifts.2,proj_time,Nat.cast_add,add_comm (i:ℝ≥0),A.law]

lemma weight_drop (g : Theory l A φ) (x : StateWord) (n : ℕ) :
    Mass.slope l x n = weight A (φ x) n - weight A (φ x) (n+1) := by
  rw [Mass.slope,show n+n+2 = (n+1)+(n+1) by omega,even_norm g,even_norm g,
    weight_split A _ n,weight_split A _ (n+1)]
  ring

#print axioms proj_time
#print axioms entry_proj
#print axioms weight_split
#print axioms weight_shift
#print axioms weight_drop

end YMCS.Marked.InfiniteBox.Inertia
