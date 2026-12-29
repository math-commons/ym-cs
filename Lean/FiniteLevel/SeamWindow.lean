import SeamDerivative
/-!
# Uniformity over the full real interval of tilts
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b g : I → ℝ} {L : Period}
variable {i : Axis} {z : ℂ} {d : ℕ}

theorem uniformize {A : I → Type} (a : ∀ j, Nonempty (A j)) {P : ∀ j, A j → Prop}
    (h : ∀ x : ∀ j, A j, ∀ᶠ j in lmt, P j (x j)) :
    ∀ᶠ j in lmt, ∀ y, P j y := by
  have f (j : I) : ∃ y, P j y → ∀ t, P j t := by
    by_cases u : ∀ t, P j t
    · exact ⟨Classical.choice (a j),fun _ => u⟩
    push Not at u
    obtain ⟨t,v⟩ := u
    exact ⟨t,fun b => False.elim (v b)⟩
  choose x p using f
  filter_upwards [h x] with j u using p j u

lemma tilt_eq (N : Shape) (β x : ℝ) :
    tilt N β x = β * (1-x/V N) := by unfold tilt; ring

lemma moved (q : Family lmt W b L) {u : I → ℝ}
    (h : Tendsto u lmt (𝓝 1)) : Family lmt W (fun j => b j * u j) L := by
  refine ⟨q.live,q.escapes.atTop_mul_pos one_pos h,q.parity,fun i => ?_⟩
  have a := (q.spans i).div h one_ne_zero
  rw [div_one] at a
  refine a.congr' (Eventually.of_forall fun j => ?_)
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev]
  ring

lemma moving (q : Family lmt W b L) {u : I → ℝ} (h : ∀ j, |u j| ≤ C) :
    Family lmt W (fun j => tilt (W j) (b j) (u j)) L := by
  have z : Tendsto (fun j => u j / V (W j)) lmt (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_)
      ((tendsto_const_nhds (x:=C)).div_atTop q.large)
    rw [Function.comp_apply,abs_div,abs_of_pos (Vpos _)]
    exact div_le_div_of_nonneg_right (h j) (Vpos _).le
  have y := z.const_sub 1
  rw [sub_zero] at y
  simp only [tilt_eq]
  exact moved q y

theorem across (q : Family lmt W b L) (k : ℤ) (i : Axis) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ x : ℝ, |x| ≤ C → ∀ F : Layer (W j) i,
      ‖probe (tilt (W j) (b j) x) k (spatial F)
        (total (W j) (tilt (W j) (b j) x) k)‖ < δ := by
  have h : ∀ᶠ j in lmt, ∀ u : {x : ℝ // |x| ≤ C}, ∀ F : Layer (W j) i,
      ‖probe (tilt (W j) (b j) u) k (spatial F)
        (total (W j) (tilt (W j) (b j) u) k)‖ < δ := by
    refine uniformize (fun _ => ⟨⟨0,by simpa using p⟩⟩) ?_
    intro u
    exact uniform (moving q (u:=fun j => u j) (fun j => (u j).property)) k i a
  filter_upwards [h] with j y x z using y ⟨x,z⟩

#print axioms uniformize
#print axioms moved
#print axioms moving
#print axioms across

end Seam

end YMCS.Marked.FiniteLevel.Flow
