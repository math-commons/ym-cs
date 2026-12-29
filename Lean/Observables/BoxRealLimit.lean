import BoxRealThree

/-!
# A common exponential rate for every finite word and all comparable real periods
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}

lemma cost3_eq (C K μ : ℝ) (d n : ℕ) :
    cost3 (C * exp (μ/4*n)) K (32*small d μ n) =
      cost3 C K (32*pref d) * exp (-(μ/8))^n := by
  have t (X : ℝ) : √(X * exp (μ/4*n) * (32*small d μ n)) =
      √(X * (32*pref d)) * exp (-(μ/8))^n := by
    have h := cost (X*2) μ d n
    rw [show X*exp (μ/4*n)*(32*small d μ n) =
      X*2*exp (μ/4*n)*(16*small d μ n) by ring,h,Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    congr 2
    ring
  unfold cost3
  rw [add_mul,add_mul,t,← mul_assoc K C,t,← mul_assoc K (K*C),t]

def Exhaustion (l : ℕ) (μ : ℝ) :=
  ∀ {m : ℕ} (P : Plan m), Valid P →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ᶠ n in atTop, ∀ L : Period, Range n M L →
      dist (physical l P L) (plane l P) ≤ C * exp (-μ)^n

lemma lower_rate {u v : ℝ} (e : u ≤ v) (c : 0 ≤ C) (n : ℕ) :
    C * exp (-v)^n ≤ C * exp (-u)^n :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (neg_le_neg e)) n) c

theorem real_boxes (s : Scalar l r) : ∃ μ, 0 < μ ∧ Exhaustion l μ := by
  obtain ⟨η,y,t⟩ := infinite_words s
  have g₀ := s
  obtain ⟨Z₀,z,d,μ,f,p,_,v,g⟩ := s
  refine ⟨min (μ/8) η,lt_min (by positivity) y,?_⟩
  intro m P h
  obtain ⟨C,j,e,b⟩ := growth g₀ h
  obtain ⟨D,a,q⟩ := (t P h).2
  let K := (3*(d:ℝ))^2
  let F := cost3 C K (32*pref d)
  have u : 0 ≤ F := by unfold F cost3; positivity
  refine ⟨F+D,by positivity,fun M => ?_⟩
  filter_upwards [h.rooms,b,polynomial_cost (show 0 < μ/4 by positivity) j,
    q,charges f g v p M] with n i o r w c
  intro L s
  have l₀ : band n n := ⟨le_rfl,by omega⟩
  have H := (o _ _ _ l₀ l₀ l₀).mono (mul_le_mul_of_nonneg_left r e)
  have T := to_cube i H (by positivity) (sq_nonneg _) c h s
  rw [cost3_eq] at T
  rw [add_mul]
  exact (dist_triangle _ (view l P n n n) _).trans (add_le_add
    (T.trans (lower_rate (min_le_left _ _) u n))
    ((w _ _ _ l₀ l₀ l₀).trans (lower_rate (min_le_right _ _) a n)))

#print axioms cost3_eq
#print axioms lower_rate
#print axioms real_boxes

end YMCS.Marked.InfiniteBox
