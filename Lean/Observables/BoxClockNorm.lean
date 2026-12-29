import BoxClockDouble

/-!
# Contraction on every positive-time word by moving the far reflection plane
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

lemma torus_limit (s : Scalar l r) {f : ℕ → ℝ} (u : Tendsto f atTop atTop)
    (h : Function.Injective (pair (move P t₀) (move P t₀)).pos) :
    Tendsto (fun n => torus l P (f n) t₀) atTop
      (𝓝 (gram l (move P t₀) (move P t₀)).re) := by
  have q : Comparable atTop (fun n => sides (f n)) :=
    ⟨fun n => 2 * f n,1,one_pos,u.const_mul_atTop two_pos,Eventually.of_forall
      fun n i => ⟨le_rfl,by rw [one_mul];exact le_rfl⟩⟩
  exact (Complex.continuous_re.tendsto _).comp ((limit s h q).const_mul (sign P))

theorem diagonal_le (s : Scalar l r) (h : Upper P) (p : 0 ≤ t₀) :
    (gram l (move P t₀) (move P t₀)).re ≤ (gram l P P).re := by
  rcases p.eq_or_lt with e|v
  · rw [← e,move_zero]
  obtain ⟨b,g⟩ := fits_exists h
  let f := fun n : ℕ => b+2^n*t₀
  have y := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  have u : Tendsto f atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_left g.1.le) (y.atTop_mul_const v)
  have x := torus_limit s u (pair_inj (h.move_upper _ v.le) (h.move_upper _ v.le))
  have a := torus_limit s u (pair_inj (h.move_upper _ (le_refl 0)) (h.move_upper _ (le_refl 0)))
  have z := torus_limit s u (past_inj g)
  have j := a.add ((z.sub a).div_atTop y)
  rw [add_zero,move_zero] at j
  refine le_of_tendsto_of_tendsto x j ?_
  filter_upwards [large_sides (past_inj g) u] with n q
  have t := g.later (show 0 ≤ f n - b by unfold f; simp; positivity) (by linarith : b+(f n-b) ≤ f n)
  have w := wrap l P (f n) b (t.clear t) q
  rw [show f n - b = 2^n*t₀ by unfold f;ring] at w
  have e := dyadic_bound l g v.le n (le_refl (f n))
  rw [w] at e
  exact e

open scoped NNReal
def advance (x : StateWord) (t : ℝ≥0) : StateWord :=
  ⟨x.count,move x.data t,x.upper.move_upper _ t.2⟩

lemma Realizes.contract {φ : StateWord → E} (a : Realizes l φ) (s : Scalar l r)
    (x : StateWord) (t : ℝ≥0) : ‖φ (advance x t)‖ ≤ ‖φ x‖ := by
  have h : (kernel l (advance x t) (advance x t)).re ≤ (kernel l x x).re :=
    diagonal_le s x.upper t.2
  rw [← a.inner,← a.inner,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ((‖φ (advance x t)‖:ℂ)^2).re ≤ ((‖φ x‖:ℂ)^2).re at h
  simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using h

#print axioms torus_limit
#print axioms diagonal_le
#print axioms Realizes.contract

end YMCS.Marked.InfiniteBox
