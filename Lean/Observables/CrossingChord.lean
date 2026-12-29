import CrossingVectors

/-!
# A uniform exponential bound for each unit move inside the first third of a cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Crossing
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

lemma ceiling {f : ℕ → ℝ} (p : Midpoints f n) (b : 0 < n)
    (u : f 0 ≤ C) (v : f n ≤ C) {j : ℕ} (e : j ≤ n) : f j ≤ C := by
  have d : 0 < (n:ℝ) := by exact_mod_cast b
  apply (mul_le_mul_iff_right₀ d).mp
  have l : (j:ℝ) ≤ n := by exact_mod_cast e
  linarith only [p.chord j e,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_left u (sub_nonneg.mpr l)]

def jump (l : ℕ) (x : StateWord) (n j : ℕ) :=
  oscillation (InfiniteBox.corr l x.data (sides (halfLength n))) j j

lemma jump_bound (p : Scalar l r) (x : StateWord) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, jump l x n j ≤ (C*exp (-μ)^j)^2 := by
  obtain ⟨_,_,_,μ,f,b,t₀,v,a⟩ := p
  have s : Scalar l r := ⟨_,_,_,_,f,b,t₀,v,a⟩
  obtain ⟨B,h⟩ := one_late s f a b v x.upper
  let K := max 0 (max B (timeWeight μ 0 * curvature l x 0 + 1))
  have y : 0 ≤ K := le_max_left _ _
  refine ⟨μ,√K,v,sqrt_nonneg _,?_⟩
  filter_upwards [h,(weighted_limit s x μ 0).eventually (gt_mem_nhds (lt_add_one _)),
    weighted_midpoints l μ x.upper,eventually_gt_atTop 0] with n t i q e
  intro j g
  have w := ceiling (C:=K) q e (i.le.trans ((le_max_right _ _).trans (le_max_right _ _)))
    (t.trans ((le_max_left _ _).trans (le_max_right _ _))) g
  change timeWeight μ j * jump l x n j ≤ K at w
  rw [mul_pow,sq_sqrt y,← exp_nat_mul,← exp_nat_mul]
  push_cast
  rw [show 2*((j:ℝ)* -μ) = -(2*j*μ) by ring,exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _),mul_comm]
  exact w

lemma fit (x : StateWord) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ n+1 → Fits (advance x j).data (halfLength n) := by
  obtain ⟨b,h⟩ := fits_exists x.upper
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop b)]
    with n v
  intro j e
  have u : (j:ℝ) ≤ n+1 := by exact_mod_cast e
  change Fits (move x.data (↑(j:ℝ≥0):ℝ)) _
  rw [NNReal.coe_natCast]
  exact h.later (by positivity) (by unfold halfLength;linarith)

#print axioms ceiling
#print axioms jump_bound
#print axioms fit

end YMCS.Marked.InfiniteBox.Crossing
