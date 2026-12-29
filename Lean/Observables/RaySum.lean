import RayLoss

/-!
# The finite Gram inequality for negative off-diagonal real parts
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

lemma sum_bound (v : ℕ → E) (h : ∀ i, ‖v i‖^2 = H) (n : ℕ)
    (q : ∀ i j, i < j → j < n → (⟪v i,v j⟫_ℂ).re ≤ -K) :
    ‖∑ i ∈ range n, v i‖^2 ≤ n*H - n*((n:ℝ)-1)*K := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun i j b e => q i j b (Nat.lt_succ_of_lt e))
    have y : (⟪∑ i ∈ range n, v i,v n⟫_ℂ).re ≤ n*(-K) := by
      rw [sum_inner,Complex.re_sum]
      refine le_trans (sum_le_sum (fun i e => q i n (mem_range.mp e) (Nat.lt_succ_self _))) ?_
      simp
    rw [sum_range_succ,norm_add_sq (𝕜:=ℂ),h,RCLike.re_to_complex]
    push_cast
    linarith only [a,y]

theorem finite_gram (v : ℕ → E) (h : ∀ i, ‖v i‖^2 = H) (p : 1 < n)
    (q : ∀ i j, i < j → j < n → (⟪v i,v j⟫_ℂ).re ≤ -K) :
    K ≤ H / ((n:ℝ)-1) := by
  have o : (1:ℝ) < n := by exact_mod_cast p
  rw [le_div_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by linarith)
  linarith only [(sq_nonneg _).trans (sum_bound v h n q)]

#print axioms sum_bound
#print axioms finite_gram

end YMCS.Marked.InfiniteBox.Elementary
