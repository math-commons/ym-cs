import ParityBareChart
/-!
# Bare clover fields in physical normalization

Absorb the reference constant into the scalar part of the insertion.
Each row then costs at most half of the available two-mark budget.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Ward.Path YMCS.SpatialCost YMCS.RowSubstitution
variable {N : Shape} {β a r t b d : ℝ}

open YMCS.Marked.XJ.Match.Compatible YMCS.MarkedIntegral
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {k : ℤ} (p : Setup l τ k)


def field (a β : ℝ) (k : ℤ) (m : ℕ+) (d : ℝ) (e : Label) (x : Site N) (U : Field N) :=
  (d:ℂ)^3 * Q a β k m e x U

def factor := 2 * Real.exp 8 * (1 + Real.exp (p.s₂.r*6) * limitCost p.t)

lemma factor_pos : 0 < factor p := by unfold factor limitCost; positivity

def size (a β d : ℝ) := factor p * β * (d/a)^3

lemma size_pos (ha : 0 < a) (hb : 0 < β) (hd : 0 < d) : 0 < size p a β d :=
  mul_pos (mul_pos (factor_pos p) hb) (pow_pos (div_pos hd ha) _)

variable (m : ℕ+) (e : Label) (x : Site N)

lemma valid : Bounded (field a β k m d e x) ∧ GaugeFixed (field a β k m d e x) := by
  have c : Continuous (field a β k m d e x) :=
    continuous_const.mul (((Y_continuous β x e).sub continuous_const).div_const _)
  obtain ⟨C,q⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  refine ⟨⟨c.measurable,|C|,abs_nonneg _,fun U => (q U (Set.mem_univ _)).trans (le_abs_self _)⟩,?_⟩
  intro g U
  rw [field,field,Q_rotated]

def input (β : ℝ) := (factor p * β)⁻¹ • analytic x e p.t β

def offset (a β : ℝ) (k : ℤ) (m : ℕ+) (d : ℝ) (e : Label) :=
  -(((d:ℂ)/(a:ℂ))^3 * center β k m e)

theorem field_read (ha : 0 < a) (hb : 0 < β) (hd : 0 < d) :
    FieldSeries p.t p.c (fun U => (field a β k m d e x U - offset a β k m d e) /
      (size p a β d:ℂ)) (input p e x β) := by
  intro u hu disk
  have f := factor_pos p
  simp only [input,map_smul,reads x e (t:=p.t) (β:=β) u hu disk,field,Q,offset,size,Complex.real_smul]
  push_cast
  have na := Complex.ofReal_ne_zero.mpr ha.ne'
  have nb := Complex.ofReal_ne_zero.mpr hb.ne'
  have nd := Complex.ofReal_ne_zero.mpr hd.ne'
  have nf := Complex.ofReal_ne_zero.mpr f.ne'
  field_simp
  ring

theorem field_price (hb : 0 < β) :
    cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) (input p e x β) ≤ 1 / (2 * Real.exp 8) := by
  have f := factor_pos p
  rw [input,scaleCost,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine (analytic_price x e p.s₂.disk.data.pos.le p.pos.le hb.le).trans ?_
  rw [factor]
  field_simp
  nlinarith

#print axioms valid
#print axioms field_read
#print axioms field_price
end YMCS.Torus.ParityClover.Bare
end
