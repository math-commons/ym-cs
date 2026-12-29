import SquareRank
import CutBand

/-!
# From the population outside a trial band to one square purity
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}

lemma fraction_rest (h : HeatList f X) (p : 0 < t) (d : ℕ) :
    fraction X d t = rest X d t / exp (f t) := by
  have e : tail X d t = rest X d t / X 0 ^ t :=
    ((h.rest_sum d p).hasSum.div_const (X 0 ^ t)).tsum_eq
  rw [fraction,e,thermal_mass h p,div_div_div_cancel_right₀ (rpow_pos_of_pos h.top t).ne']

lemma head_cs (h : HeatList f X) (p : 0 < t) (d : ℕ) :
    (∑ i ∈ range d, X i ^ t)^2 ≤ d * exp (f (2*t)) := by
  have q := sum_mul_sq_le_sq_mul_sq (range d) (fun _ => (1:ℝ)) (fun i => X i ^ t)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at q
  refine q.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e : ∀ i, (X i ^ t)^2 = X i ^ (2*t) := by
    intro i
    rw [sq,← Real.rpow_add_of_nonneg (h.1 _) p.le p.le,two_mul]
  simp_rw [e]
  exact (le_add_of_nonneg_right (rest_nn h d (2*t))).trans_eq (h.sides d (by positivity))

theorem fraction_purity (h : HeatList f X) (p : 0 < t)
    (b : fraction X d t ≤ δ) (u : δ ≤ 1) :
    (1-δ)^2 ≤ (d:ℝ) * exp (f (2*t) - 2*f t) := by
  rw [fraction_rest h p,div_le_iff₀ (exp_pos _)] at b
  have j : (1-δ)*exp (f t) ≤ ∑ i ∈ range d, X i ^ t := by
    linarith only [h.sides d p,b]
  rw [exp_sub,two_mul (f t),exp_add,← sq,← mul_div_assoc,le_div_iff₀ (by positivity),← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr u) (exp_pos _).le) j 2).trans
    (head_cs h p d)

lemma band_purity {β w : ℕ → ℝ} (a : Profile β w 1 l P)
    (j : ∀ i, 0 < β i) (e : Tendsto β atTop (𝓝[>] 0)) (c : 0 < R)
    (v : Trace (box P R)) (b : Integrated.BandShape β w 1 l R 1 2 2 d δ) (q : δ ≤ 1) :
    (1-δ)^2 ≤ (d:ℝ) * purity (box P R) 2 2 := by
  have p : (0:ℝ) < 2 := by norm_num
  obtain ⟨Y,f⟩ := v.lists p p
  have h := b.population a j e c p p one_pos f
  simpa only [mul_one,purity] using fraction_purity f one_pos h q

#print axioms fraction_rest
#print axioms head_cs
#print axioms fraction_purity
#print axioms band_purity

end YMCS.Five.Exterior.Slab
