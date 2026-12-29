import RealFiber

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


open Real

variable {τ β : ℝ} {C : Cov M}

def topCost (τ : ℝ) := 27 * IntervalSymbol.A^2 + τ * (36 * IntervalSymbol.A^2) * 12
lemma top_pos (ht : 0 < τ) : 0 < topCost τ := by unfold topCost IntervalSymbol.A; positivity

/-- The bounds apply even to the lowest nonzero momentum of a growing
torus. No sum of earlier constants is paid as a product. -/
theorem Orbit.sandwich (r : Orbit τ M β C) (ht : 0 < τ) {q : Mode M} (hq : q ≠ 0)
    (i : Axis) : bottom ≤ C q i * momentumSq q ∧ C q i * momentumSq q ≤ topCost τ := by
  obtain ⟨n,d,a,_,ha,hh⟩ := r.formula_all
  have e : C q i = initial n q i + τ * ∑ j ∈ range d, mass (a j) q i := by
    apply Complex.ofReal_injective
    rw [hh q hq i,formula]
    simp only [bare_real,noise_real,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum]
  have h : 0 ≤ ∑ j ∈ range d, mass (a j) q i := sum_nonneg fun _ _ => mass_nonneg _ _ _
  have hq' := momentum_pos hq
  rw [e,add_mul]
  exact ⟨(initial_floor n hq i).trans (le_add_of_nonneg_right (by positivity)),
    add_le_add (initial_cap _ _ _) (mul_le_mul
      (mul_le_mul_of_nonneg_left (noise_cap d a ha q i) ht.le)
      (momentum_cap _) hq'.le (by positivity))⟩

theorem Orbit.bounds_h (r : Orbit τ M β C) (ht : 0 < τ) {q : Mode M} (hq : q ≠ 0)
    (i : Axis) : momentumSq q / topCost τ ≤ h C q i ∧ h C q i ≤ momentumSq q / bottom := by
  have hp := (Schur.history (r.history ht)).2.1 q i
  obtain ⟨lo,hi⟩ := r.sandwich ht hq i
  rw [h,← one_div,div_le_div_iff₀ (top_pos ht) hp,div_le_div_iff₀ hp bottom_pos]
  constructor <;> linarith

lemma Orbit.bounds_size (r : Orbit τ M β C) (ht : 0 < τ) {q : Mode M} (hq : q ≠ 0) :
    momentumSq q ^ 2 / topCost τ ≤ size (h C q) (k q) ∧
    size (h C q) (k q) ≤ momentumSq q ^ 2 / bottom := by
  have eq (u : ℝ) : momentumSq q ^ 2 / u =
      ∑ i, momentumSq q / u * Complex.normSq (k q i) := by
    rw [← mul_sum,div_mul_eq_mul_div,sq]
    rfl
  rw [eq,eq]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (r.bounds_h ht hq i).1
    (Complex.normSq_nonneg _),sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (r.bounds_h ht hq i).2 (Complex.normSq_nonneg _)⟩

def floorMetric (τ : ℝ) := bottom / topCost τ ^ 2
def ceilMetric (τ : ℝ) := topCost τ / bottom ^ 2

lemma floor_pos (ht : 0 < τ) : 0 < floorMetric τ :=
  div_pos bottom_pos (sq_pos_of_pos (top_pos ht))

lemma ceil_pos (ht : 0 < τ) : 0 < ceilMetric τ :=
  div_pos (top_pos ht) (sq_pos_of_pos bottom_pos)

theorem Orbit.metric (r : Orbit τ M β C) (ht : 0 < τ) {q : Mode M} (hq : q ≠ 0)
    (i j : Axis) :
    floorMetric τ ≤ FourierMinimum.face (h C q) (k q) i j ∧
      FourierMinimum.face (h C q) (k q) i j ≤ ceilMetric τ := by
  have a := bottom_pos
  have b := top_pos ht
  have c := momentum_pos hq
  have hc := (Schur.history (r.history ht)).2.1
  obtain ⟨s,t⟩ := r.bounds_size ht hq
  rw [FourierMinimum.face]
  have comp (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      momentumSq q / x * (momentumSq q / x) / (momentumSq q ^ 2 / y) = y / x ^ 2 := by
    field_simp
  have hi := r.bounds_h ht hq i
  have hj := r.bounds_h ht hq j
  constructor
  · rw [floorMetric,← comp _ _ b a]
    exact div_le_div₀ (mul_nonneg (hpos hc _ _).le (hpos hc _ _).le)
      (mul_le_mul hi.1 hj.1 (by positivity) (hpos hc _ _).le) (denom hc hq) t
  · rw [ceilMetric,← comp _ _ a b]
    exact div_le_div₀ (by positivity) (mul_le_mul hi.2 hj.2 (hpos hc _ _).le (by positivity))
      (by positivity) s

end
end YMCS.Torus.Schur
