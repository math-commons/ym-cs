import BellCapacity
/-!
# Gaussian comparison at the unmodified central scale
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
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def natural (N : Shape) (β : ℝ) := β/√(V N)

lemma scale (N : Shape) (β : ℝ) (a : ℝ) : stepAt N β a = a * natural N β := by
  unfold stepAt natural
  ring

lemma rescale (N : Shape) (k : ℤ) (p : 0 < β) (e : 0 < a) (z : ℂ) :
    tr N k β (natural N β) z = tr N k β (stepAt N β a) (z/a) ∧
    gaussian (heat N k β) z = gaussian (speed N k β (stepAt N β a)) (z/a) := by
  have m := Complex.ofReal_ne_zero.mpr e.ne'
  constructor
  · rw [rewrite_tr _ _ p,rewrite_tr _ _ p,scale,Complex.ofReal_mul]
    congr 1
    field_simp
  rw [speed_eq,gaussian,gaussian,quadratic,quadratic,Complex.ofReal_mul,Complex.ofReal_pow]
  congr 1
  field_simp

variable (u : Central lmt W k b a) (e : 0 < a) (q : Family lmt W b L)
include u e q

theorem Central.approx (t : ℝ) (h : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t →
      ‖tr (W i) k (b i) (natural (W i) (b i)) z - gaussian (heat (W i) k (b i)) z‖ < δ := by
  unfold Central at u
  filter_upwards [q.good,u.approx q (t/a) h] with i g j z v
  obtain ⟨r,s⟩ := rescale (W i) k g.2.pos e z
  rw [r,s]
  apply j
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg e.le]
  exact div_le_div_of_nonneg_right v e.le

theorem Central.zeros (t : ℝ) :
    ∀ᶠ i in lmt, ∀ s : ℂ, ‖s-b i‖ ≤ t * natural (W i) (b i) → complexZ (W i) s k ≠ 0 := by
  unfold Central at u
  filter_upwards [u.zeros q (t/a)] with i y s j
  apply y
  rwa [scale,← mul_assoc,div_mul_cancel₀ _ e.ne']

#print axioms scale
#print axioms rescale
#print axioms Central.approx
#print axioms Central.zeros
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
