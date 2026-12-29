import CylinderDiagonal

/-!
# The time shift of each word is a contraction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma diagonal_limit (l : ℕ) {f : ℕ → ℝ} (u : Tendsto f atTop atTop)
    (h : Separated S.x S.y (pair (move P t₀) (move P t₀))) :
    Tendsto (fun n => diagonal S l P (f n) t₀) atTop
      (𝓝 (gram S l (move P t₀) (move P t₀)).re) :=
  (Complex.continuous_re.tendsto _).comp
    (((tends l S.px S.py h).comp (u.const_mul_atTop two_pos)).const_mul (sign P))

theorem diagonal_le (l : ℕ) (h : Forward S.x S.y P) (p : 0 ≤ t₀) :
    (gram S l (move P t₀) (move P t₀)).re ≤ (gram S l P P).re := by
  rcases p.eq_or_lt with e|v
  · rw [← e,move_zero]
  obtain ⟨b,g⟩ := within_exists (S:=S) h
  let f := fun n : ℕ => b+2^n*t₀
  have y := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  have u : Tendsto f atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_left g.1.le) (y.atTop_mul_const v)
  have x := diagonal_limit (S:=S) l u ((h.later v.le).pair (h.later v.le))
  have a := diagonal_limit (S:=S) l u ((h.later (le_refl 0)).pair (h.later (le_refl 0)))
  have z := diagonal_limit (S:=S) l u (past g)
  have j := a.add ((z.sub a).div_atTop y)
  rw [add_zero,move_zero] at j
  refine le_of_tendsto_of_tendsto x j ?_
  filter_upwards [(u.const_mul_atTop two_pos).eventually ((past g).clear S.px S.py)] with n q
  have t := g.later (show 0 ≤ f n - b by unfold f; simp; positivity) (by linarith : b+(f n-b) ≤ f n)
  have w := wrap l P (f n) b (t.clear t) q
  rw [show f n - b = 2^n*t₀ by unfold f;ring] at w
  have e := dyadic_bound l g v.le n (le_refl (f n))
  rw [w] at e
  exact e

def advance (x : Word S) (t : ℝ≥0) : Word S :=
  ⟨x.count,move x.data t,x.upper.later t.2⟩

lemma Realizes.contract {φ : Word S → E} (a : Realizes l φ)
    (x : Word S) (t : ℝ≥0) : ‖φ (advance x t)‖ ≤ ‖φ x‖ := by
  have h : (kernel l (advance x t) (advance x t)).re ≤ (kernel l x x).re :=
    diagonal_le (S:=S) l x.upper t.2
  rw [← a.inner,← a.inner,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ((‖φ (advance x t)‖:ℂ)^2).re ≤ ((‖φ x‖:ℂ)^2).re at h
  simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using h

#print axioms diagonal_limit
#print axioms diagonal_le
#print axioms Realizes.contract

end YMCS.Marked.InfiniteBox.Cylinder
