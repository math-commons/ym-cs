import LoopTimeUnitRows
/-!
# Convergence of moving physical-time differences on the sampled unit interval
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

def unitTicks (G : Grid I) (j : I) := G.ticks j 1

lemma Grows.unit_ticks (h : G.Grows f) : G.At f (fun j => (G.unitTicks j:ℤ)) 1 :=
  h.tick zero_lt_one

lemma Grows.unit_pos (h : G.Grows f) : ∀ᶠ j in f, 0 < G.unitTicks j :=
  (h.first zero_lt_one).mono fun _ p => p.1

lemma Grows.cell (h : G.Grows f) (t : ℝ) :
    G.At f (fun j => UnitTime.cell (G.unitTicks j) t) t := by
  have h₁ := (show Tendsto (fun j => G.mesh j * ((G.unitTicks j:ℤ):ℝ)) f (𝓝 1)
    from h.unit_ticks).mul_const t
  simp only [one_mul,Int.cast_natCast,mul_assoc] at h₁
  have h₂ := h₁.sub h.fine
  rw [sub_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ h₁ ?_ ?_
  · filter_upwards [h.pos] with j p
    have a := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one ((G.unitTicks j:ℝ)*t)).le p.le
    unfold UnitTime.cell
    linarith
  filter_upwards [h.pos] with j p
  exact mul_le_mul_of_nonneg_left (Int.floor_le _) p.le

def Samples (G : Grid I) (f : Filter I) (F : I → ℤ → ℂ) (K : ℝ≥0 → ℂ) : Prop :=
  ∀ {s : ℝ≥0} {z : I → ℤ}, 0 < s → G.At f z s → Tendsto (fun j => F j (z j)) f (𝓝 (K s))

lemma Samples.jump {F : I → ℤ → ℂ} {K : ℝ≥0 → ℂ} (p : G.Samples f F K) (h : G.Grows f) :
    G.Samples f (fun j => jump (G.unitTicks j) (F j)) (lowerByOne K) := by
  intro s z b c
  have w : G.At f (fun j => z j + G.unitTicks j) ((s+1:ℝ≥0):ℝ) := by
    rw [NNReal.coe_add,NNReal.coe_one]
    exact c.add h.unit_ticks
  exact (p b c).sub (p (add_pos b zero_lt_one) w)

variable {D : RowsAt I} (h : G.RowLimit f S D) (a : TestWord)
include h

lemma RowLimit.samples :
    G.Samples f (fun j => D j a) (scan S a) := h.positive a

lemma RowLimit.second :
    G.Samples f (fun j => bend (G.unitTicks j) (D j a)) (scanBend S a) :=
  Samples.jump (Samples.jump (h.samples a) h.grows) h.grows

lemma RowLimit.third :
    G.Samples f (fun j => jump (G.unitTicks j) (bend (G.unitTicks j) (D j a)))
      (lowerByOne (scanBend S a)) :=
  Samples.jump (h.second a) h.grows

lemma RowLimit.integral_one {s : ℝ} (p : 0 < s.toNNReal) :
    Tendsto (fun j => jump (G.unitTicks j) (bend (G.unitTicks j) (D j a))
      (UnitTime.cell (G.unitTicks j) s)) f (𝓝 (lowerByOne (scanBend S a) s.toNNReal)) := by
  apply h.third a p
  rw [Real.coe_toNNReal _ (Real.toNNReal_pos.mp p).le]
  exact h.grows.cell s

lemma RowLimit.integral_two {s t : ℝ} (p : 0 < s.toNNReal) (q : 0 < t.toNNReal) :
    Tendsto (fun j => bend (G.unitTicks j) (D j a) (UnitTime.cell (G.unitTicks j) s +
      UnitTime.cell (G.unitTicks j) t)) f (𝓝 (scanBend S a (s.toNNReal+t.toNNReal))) := by
  apply h.second a (add_pos p q)
  rw [NNReal.coe_add,Real.coe_toNNReal _ (Real.toNNReal_pos.mp p).le,
    Real.coe_toNNReal _ (Real.toNNReal_pos.mp q).le]
  exact (h.grows.cell s).add (h.grows.cell t)

end Grid

#print axioms Grid.Grows.unit_ticks
#print axioms Grid.Grows.unit_pos
#print axioms Grid.Grows.cell
#print axioms Grid.Samples.jump
#print axioms Grid.RowLimit.samples
#print axioms Grid.RowLimit.second
#print axioms Grid.RowLimit.third
#print axioms Grid.RowLimit.integral_one
#print axioms Grid.RowLimit.integral_two

end YMCS.Torus.WilsonLoop.Time
