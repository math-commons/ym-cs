import NoisePolynomial

/-!
# Retain the background word when a noisy link entry is expanded
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Angular Real
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos
open YMCS.Torus.Vacuum.Slice (cont_factor)
variable {M : Shape} {s b c d R C : ℝ}
variable {f g : Field M → ℂ}
variable {T : Finset (Site M × Axis)}


def remainderAt (s : ℝ) (g f : Field M → ℂ) (W : Field M) :=
  (∫ V, g V * f (V*W) ∂noiseLaw M s) - g 1*f W

lemma constant_remainder (u : NoiseMoment s b g) (z : ℂ) :
    LinkPoly T R (‖z‖*b) (remainderAt s g (fun _ => z)) := by
  letI := noise_field_prob M s
  have y : remainderAt s g (fun _ => z) =
      fun _ => z*(∫ V, dev g V ∂noiseLaw M s) := by
    funext W
    rw [remainderAt,integral_mul_const]
    simp only [dev,integral_sub (noise_int s u.ct) (integrable_const _),integral_const,
      probReal_univ,one_smul]
    ring
  rw [y]
  refine (LinkPoly.constant _).lift ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left u.first (norm_nonneg _)

lemma weighted_int (s : ℝ) (w : Continuous g) (p : Continuous f) (W : Field M) :
    Integrable (fun V => g V*f (V*W)) (noiseLaw M s) :=
  noise_int _ (w.mul (p.comp (continuous_id.mul continuous_const)))

lemma add_remainder {q : Field M → ℂ} (s : ℝ) (w : Continuous g) (p : Continuous f)
    (t : Continuous q) :
    remainderAt s g (fun W => f W+q W) =
      fun W => remainderAt s g f W + remainderAt s g q W := by
  funext W
  simp only [remainderAt,mul_add,integral_add (weighted_int s w p W) (weighted_int s w t W)]
  ring

lemma entry_product (e : Site M × Axis) (i j : Color) (V W : Field M) :
    entryAt e i j (V*W) =
      entryAt e i 0 V * entryAt e 0 j W + entryAt e i 1 V * entryAt e 1 j W := by
  change ((V e).val*(W e).val) i j = _
  rw [Matrix.mul_apply,Fin.sum_univ_two]; rfl

lemma link_remainder (s : ℝ) (w : Continuous g) (p : Continuous f)
    (e : Site M × Axis) (i j : Color) :
    remainderAt s g (fun W => entryAt e i j W*f W) = fun W =>
      entryAt e 0 j W * remainderAt s (fun V => g V * entryAt e i 0 V) f W +
      entryAt e 1 j W * remainderAt s (fun V => g V * entryAt e i 1 V) f W := by
  funext W
  have e₀ (V : Field M) : g V * (entryAt e i j (V*W)*f (V*W)) =
      entryAt e 0 j W * ((g V * entryAt e i 0 V) * f (V*W)) +
      entryAt e 1 j W * ((g V * entryAt e i 1 V) * f (V*W)) := by
    rw [entry_product]
    ring
  have t := e₀ 1
  rw [one_mul] at t
  have k (a : Color) : Integrable (fun V => entryAt e a j W *
      ((g V * entryAt e i a V) * f (V*W))) (noiseLaw M s) := (weighted_int s (w.mul (entry_ct e i a)) p W).const_mul (entryAt e a j W)
  simp only [remainderAt,e₀,integral_add (k 0) (k 1),integral_const_mul,t]
  ring

theorem poly_remainder (h : (∫ g, defect g ∂linkNoise s) ≤ b)
    (p : 0 ≤ b) (a : LinkPoly T (4*R) c f) (v : NoiseMoment s d g) :
    LinkPoly T R (c*(d+4*b)) (remainderAt s g f) := by
  induction a generalizing g d with
  | constant z =>
    exact (constant_remainder v z).lift
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  | add a t x y =>
    rw [add_remainder s v.ct a.ct t.ct,add_mul]
    exact (x v).add (y v)
  | @link e h₀ i j c f a t =>
    rw [link_remainder s v.ct a.ct]
    have y (k : Color) := LinkPoly.link h₀ k j (t (v.mul (moment_entry h p e i k)))
    exact ((y 0).add (y 1)).lift (le_of_eq (by ring))
  | lift _ e z =>
    exact (z v).lift (mul_le_mul_of_nonneg_right e (add_nonneg v.nonneg (by positivity)))

theorem noise_analytic (h : (∫ g, defect g ∂linkNoise s) ≤ b)
    (p : 0 ≤ b) (a : LinkPoly T (4*R) c f) :
    LinkPoly T R (c*(4*b)) (fun W => averaged s f W - f W) := by
  have t := poly_remainder h p a (moment_one M s)
  unfold remainderAt at t
  simpa only [zero_add,one_mul,averaged] using t

#print axioms constant_remainder
#print axioms weighted_int
#print axioms add_remainder
#print axioms entry_product
#print axioms link_remainder
#print axioms poly_remainder
#print axioms noise_analytic

end YMCS.Marked.XJ.Match.Compatible
