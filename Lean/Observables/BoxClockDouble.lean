import BoxClockPos

/-!
# A dyadic comparison for the squared norm at positive times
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {t₀ t₁ b₀ R₀ : ℝ}

lemma midpoint_bound (l : ℕ) (g : Fits P b₀) (a : 0 ≤ t₀) (v : b₀+2*t₀ ≤ R₀) :
    2 * torus l P R₀ t₀ ≤ torus l P R₀ 0 + torus l P R₀ (2*t₀) := by
  have p := g.later (t₀:=0) (by norm_num) (by linarith : b₀+0 ≤ R₀)
  have q := g.later (by positivity) v
  let W := ![move P 0,move P (2*t₀)]
  have d : ∀ i, Fits (W i) R₀ := by
    intro i;fin_cases i
    · exact p
    exact q
  have k := (Complex.nonneg_iff.mp (real_form l (by linarith [p.1] : 0 < 2*R₀)
    W d ![1,-1])).1
  have u := translation l (p.clear q) (clock t₀)
  rw [balance,zero_add,show 2*t₀-t₀=t₀ by ring] at u
  have w := translation l (q.clear p) (clock (-t₀))
  rw [balance,show 2*t₀ + -t₀=t₀ by ring,zero_sub,neg_neg] at w
  have e (t : ℝ) : sign (move P t) = sign P := rfl
  simp [W,Fin.sum_univ_two,e,u,w] at k
  simp only [torus,Complex.mul_re]
  linarith

lemma dyadic_bound (l : ℕ) (g : Fits P b₀) (a : 0 ≤ t₀)
    (n : ℕ) (v : b₀+2^n*t₀ ≤ R₀) :
    torus l P R₀ t₀ ≤ torus l P R₀ 0 +
      (torus l P R₀ (2^n*t₀) - torus l P R₀ 0) / 2^n := by
  induction n generalizing t₀ with
  | zero => simp
  | succ n ih =>
    have i : 2^(n+1)*t₀ = 2^n*(2*t₀) := by ring
    rw [i] at v ⊢
    have y : 2*t₀ ≤ 2^n*(2*t₀) := le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))
    have z := midpoint_bound l g a (by linarith : b₀+2*t₀ ≤ R₀)
    have t := ih (by positivity) v
    rw [pow_succ,← div_div]
    linarith


lemma large_sides {f : ℕ → ℝ} (p : Function.Injective P.pos) (u : Tendsto f atTop atTop) :
    ∀ᶠ n in atTop, Clear P (sides (f n)) := by
  have v := moved p
  have t : ∀ᶠ n in atTop, ∀ j i, (shift P (offset P)).pos j i < f n :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => u.eventually (eventually_gt_atTop _)
  filter_upwards [t,u.eventually (eventually_gt_atTop 0)] with n h a
  refine (shift_clear _ (offset P) _).mp (Inside.clear ?_)
  exact ⟨fun i => mul_pos two_pos a,v.1,fun j i =>
    ⟨v.2 j i,by unfold sides;linarith [h j i]⟩⟩

lemma past_inj (h : Fits P b₀) :
    Function.Injective (pair (move P (-b₀)) (move P (-b₀))).pos := by
  let Q := move P (-b₀)
  have i : Function.Injective Q.pos := fun _ _ e =>
    h.2.1.1 (funext fun k => add_right_cancel (congrFun e k))
  have y (j) : Q.pos j 2 < 0 := by
    change P.pos j 2 + clock (-b₀) 2 < 0
    simp only [clock,if_true]
    linarith [(abs_lt.mp (h.2.2 j 2)).2]
  have x (j k) : Q.pos j ≠ negateTime (Q.pos k) := by
    intro e
    have u := congrFun e 2
    simp only [negateTime,if_true] at u
    linarith [y j,y k]
  change Function.Injective (pair Q Q).pos
  intro a b
  induction a using Fin.addCases <;> induction b using Fin.addCases
  all_goals simp only [pair,Fin.append_left,Fin.append_right,Function.comp_apply]
  · exact fun e => congrArg _ (i e)
  · exact fun e => (x _ _ e).elim
  · exact fun e => (x _ _ e.symm).elim
  exact fun e => congrArg _ (i (negate_inj e))

#print axioms midpoint_bound
#print axioms dyadic_bound
#print axioms large_sides
#print axioms past_inj

end YMCS.Marked.InfiniteBox
