import CutLengthFamily
/-!
# No partition zeros at any bounded multiple of the inverse-volume scale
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
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b : I → ℝ}

def centered (N : Shape) (k : ℤ) (β : ℝ) (z : ℂ) :=
  complexZ N ((β:ℂ)-z) k / Z N β k * Complex.exp (-(moment N k β * z))

lemma center_eq (N : Shape) (k : ℤ) (q : 0 < β) (c : ℝ) (z : ℂ) :
    centered N k β z - 1 = discrepancy N k β c (z / widthAt N β c) := by
  have a := Complex.ofReal_ne_zero.mpr (width_pos N q c).ne'
  rw [discrepancy,responseAt,linear _ _ q.le c,division,
    mul_div_cancel₀ _ a,show ↑(widthAt N β c) * moment N k β * (z / widthAt N β c) =
      moment N k β * z by field_simp]
  rfl

theorem Regime.center (q : Regime lmt W k b) (t : ℝ) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t * (b i / BulkFree.volume (W i)) →
      ‖centered (W i) k (b i) z - 1‖ < δ := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  let c := Mirror.fee k D
  filter_upwards [q.prepaid,q.compact p (le_max_left 1 (96 * exp c * t)) e] with i u f z h
  have r : 0 < b i := by linarith only [u.2.1]
  rw [center_eq _ _ r c]
  refine f _ (le_trans ?_ (le_max_right _ _))
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (width_pos _ r _),
    div_le_iff₀ (width_pos _ r _)]
  exact h.trans_eq (by unfold widthAt; have a := exp_pos c; field_simp)

theorem Regime.zero_free (q : Regime lmt W k b) (t : ℝ) :
    ∀ᶠ i in lmt, ∀ s : ℂ, ‖s-b i‖ ≤ t * (b i / BulkFree.volume (W i)) →
      complexZ (W i) s k ≠ 0 := by
  filter_upwards [q.center t one_pos] with i u s h e
  rw [norm_sub_rev] at h
  have g := u _ h
  rw [centered,sub_sub_cancel,e,zero_div,zero_mul,zero_sub,norm_neg,norm_one] at g
  exact lt_irrefl _ g

#print axioms center_eq
#print axioms Regime.center
#print axioms Regime.zero_free

end Halving

end YMCS.Marked.FiniteLevel.Flow
