import BellPeak
/-!
# The central limit step and the quantitative radius at a support point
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

def stepAt (N : Shape) (β a : ℝ) := β*(a/√(V N))

def knob (k : ℤ) (D w : ℝ) := 1 / √(32*tax k D w)

lemma knob_pos (k : ℤ) (D : ℝ) (e : 0 < w) : 0 < knob k D w :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (tax_pos _ _ e)))

lemma step_pos (N : Shape) (p : 0 < β) (e : 0 < a) : 0 < stepAt N β a :=
  mul_pos p (div_pos e (Real.sqrt_pos.mpr (Vpos _)))

lemma knob_sq (k : ℤ) (D : ℝ) (e : 0 < w) : (knob k D w)^2 = 1/(32*tax k D w) := by
  rw [knob,div_pow,one_pow,Real.sq_sqrt (mul_pos (by norm_num) (tax_pos _ _ e)).le]

lemma Peak.cardinal (p : Peak N k β D w x) :
    x ≤ 2 ∧ 1 ≤ x := ⟨p.in_band.2.trans (by linarith [p.small]),p.in_band.1⟩

lemma Peak.chord_bound (p : Peak N k β D w x) (f : 0 < R)
    (e : 2*R*knob k D w / √(V N) ≤ w/4) :
    chord N k (β*x) (R*stepAt N (β*x) (knob k D w)) ≤ R^2/4 := by
  let y := x*R*knob k D w / √(V N)
  have j := knob_pos k D p.width
  have d := Vpos N
  have b := zero_lt_one.trans_le p.cardinal.2
  have m : |y| ≤ w/4 := by
    unfold y
    rw [abs_of_pos (by positivity)]
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.cardinal.1 f.le) j.le)
      (Real.sqrt_nonneg _)) e
  rw [show R*stepAt N (β*x) (knob k D w) = β*y by unfold stepAt y;ring]
  refine (p.support m).trans ?_
  unfold y
  rw [div_pow,mul_pow,knob_sq k D p.width,Real.sq_sqrt d.le]
  have l := tax_pos k D p.width
  field_simp
  linarith only [pow_le_pow_left₀ b.le p.cardinal.1 2]

lemma step_ratio (q : Family lmt W b L) (a : ℝ) :
    Tendsto (fun i => stepAt (W i) (b i) a / b i) lmt (𝓝 0) := by
  refine ((Real.tendsto_sqrt_atTop.comp q.large).const_div_atTop a).congr' ?_
  filter_upwards [q.good] with i v
  rw [stepAt,mul_div_cancel_left₀ _ v.2.pos.ne']
  rfl

#print axioms knob_pos
#print axioms step_pos
#print axioms knob_sq
#print axioms Peak.cardinal
#print axioms Peak.chord_bound
#print axioms step_ratio
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
