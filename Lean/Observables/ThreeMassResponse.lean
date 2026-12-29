import EssentialExact

/-!
# Three even-time readings and the positive first difference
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

def slope (l : ℕ) (x : StateWord) (n : ℕ) :=
  response l x (n+n) - response l x (n+n+2)

lemma even_norm (g : Theory l A φ) (x : StateWord) (n : ℕ) :
    response l x (n+n) = ‖A.T n (φ x)‖^2 := by
  rw [response,← g.products.inner,← g.shifts.2,Nat.cast_add,A.law,← A.symm]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

lemma slope_orbit (g : Theory l A φ) (x : StateWord) :
    slope l x = orbit A (φ x) 0 := by
  funext n
  rw [slope,show n+n+2 = (n+1)+(n+1) by omega,even_norm g,even_norm g]
  simp only [orbit,form,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Nat.cast_add,Nat.cast_one]
  rw [add_comm (n:ℝ≥0),A.law]

lemma half_bound (A : CommonTime.Flow E) (x : E) :
    ‖A.T 1 x‖^2 ≤ (⟪x,A.T 1 x⟫_ℂ).re := by
  let u : ℝ≥0 := 1/2
  have c : (1:ℝ≥0) = u+u := by unfold u;norm_num
  rw [c,A.law,← A.symm,← RCLike.re_to_complex,inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.contract _ _) 2

lemma curv_le_slope (g : Theory l A φ) (x : StateWord) (n : ℕ) :
    curvature l x n ≤ slope l x n := by
  rw [read_energy A g.products g.shifts,← CommonTime.commute,CommonTime.delta,
    slope_orbit g,orbit,form,map_zero,norm_zero,norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex]
  linarith only [half_bound A (A.T n (φ x))]

lemma slope_shift (g : Theory l A φ) (x : StateWord) (i j : ℕ) :
    slope l (advance x i) j = slope l x (i+j) := by
  rw [slope_orbit g,slope_orbit g]
  simp only [orbit,← g.shifts.2,map_zero,← A.law,Nat.cast_add,add_comm (i:ℝ≥0) (j:ℝ≥0)]

#print axioms even_norm
#print axioms slope_orbit
#print axioms half_bound
#print axioms curv_le_slope
#print axioms slope_shift

end YMCS.Marked.InfiniteBox.Mass
