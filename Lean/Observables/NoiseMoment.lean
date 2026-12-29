import NoisePrice

/-!
# First and second noise moments for words with repeated links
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


def entryAt (e : Site M × Axis) (i j : Color) (W : Field M) := (W e).val i j

lemma entry_ct (e : Site M × Axis) (i j : Color) : Continuous (entryAt e i j) :=
  (continuous_apply e).subtype_val.matrix_elem _ _

def dev (f : Field M → ℂ) (U : Field M) := f U - f 1

structure NoiseMoment (s b : ℝ) (f : Field M → ℂ) : Prop where
  ct : Continuous f
  small : ∀ U, ‖f U‖ ≤ 1
  first : ‖∫ U, dev f U ∂noiseLaw M s‖ ≤ b
  second : (∫ U, ‖dev f U‖^2 ∂noiseLaw M s) ≤ b

lemma noise_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Field M → E} (s : ℝ) (p : Continuous g) : Integrable g (noiseLaw M s) := by
  letI := noise_field_prob M s
  exact p.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma single_noise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : SU → E} (s : ℝ) (e : Site M × Axis) (p : Continuous g) :
    (∫ V, g (V e) ∂noiseLaw M s) = ∫ U, g U ∂linkNoise s := by
  letI := noise_prob s
  have h : MeasurePreserving (fun V : Field M => V e) (noiseLaw M s) (linkNoise s) :=
    measurePreserving_eval (fun _ => linkNoise s) e
  have t := integral_map h.measurable.aemeasurable
    (p.aestronglyMeasurable (μ:=Measure.map (fun V : Field M => V e) (noiseLaw M s)))
  rwa [h.map_eq,eq_comm] at t

lemma moment_entry (h : (∫ g, defect g ∂linkNoise s) ≤ b) (p : 0 ≤ b)
    (e : Site M × Axis) (i j : Color) : NoiseMoment s (2*b) (entryAt e i j) := by
  letI := noise_field_prob M s
  have t : Continuous (fun g : SU => g.val i j) := continuous_subtype_val.matrix_elem _ _
  refine ⟨entry_ct ..,fun V => entry_le (V e).property i j,?_,?_⟩
  · unfold dev
    rw [integral_sub (noise_int s (entry_ct _ _ _)) (integrable_const _),integral_const,
      probReal_univ,one_smul]
    unfold entryAt
    rw [single_noise s e t]
    exact (entry_mean s i j).trans (h.trans (by linarith))
  change (∫ V, ‖(V e : SU).val i j - (1:Block) i j‖^2 ∂noiseLaw M s) ≤ _
  rw [single_noise s e (show Continuous (fun g : SU => ‖g.val i j - (1:Block) i j‖^2) from
    (t.sub continuous_const).norm.pow _)]
  exact (entry_second s i j).trans (mul_le_mul_of_nonneg_left h (by norm_num))

lemma moment_one (M : Shape) (s : ℝ) : NoiseMoment s 0 (fun _ : Field M => 1) := by
  exact ⟨continuous_const,fun _ => (norm_one).le,by simp [dev],by simp [dev]⟩

lemma dev_ct (p : Continuous f) : Continuous (dev f) := p.sub continuous_const

lemma dev_mul (a : NoiseMoment s b f) (d : NoiseMoment s c g) (U : Field M) :
    ‖dev (fun x => f x*g x) U‖^2 ≤ 2*(‖dev f U‖^2 + ‖dev g U‖^2) := by
  have p : ‖dev (fun x => f x*g x) U‖ ≤ ‖dev f U‖ + ‖dev g U‖ := by
    rw [show dev (fun x => f x*g x) U = dev f U * g U + f 1 * dev g U by unfold dev;ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (d.small _))
      (mul_le_of_le_one_left (norm_nonneg _) (a.small _))
  exact (pow_le_pow_left₀ (norm_nonneg _) p 2).trans
    (by nlinarith only [sq_nonneg (‖dev f U‖ - ‖dev g U‖)])

lemma NoiseMoment.nonneg (a : NoiseMoment s b f) : 0 ≤ b :=
  (norm_nonneg _).trans a.first

lemma NoiseMoment.mul (a : NoiseMoment s b f) (d : NoiseMoment s c g) :
    NoiseMoment s (2*(b+c)) (fun U => f U * g U) := by
  have i := dev_ct a.ct
  have j := dev_ct d.ct
  have m : Integrable (fun U => ‖dev f U‖^2) (noiseLaw M s) := noise_int s (i.norm.pow 2)
  have q : Integrable (fun U => ‖dev g U‖^2) (noiseLaw M s) := noise_int s (j.norm.pow 2)
  have k : Integrable (fun U => ‖dev f U‖^2+‖dev g U‖^2) (noiseLaw M s) := m.add q
  refine ⟨a.ct.mul d.ct,fun U => (norm_mul _ _).trans_le
    (mul_le_one₀ (a.small U) (norm_nonneg _) (d.small U)),?_,?_⟩
  · have p : ‖∫ U, dev f U * dev g U ∂noiseLaw M s‖ ≤ b+c := by
      have e (U : Field M) : ‖dev f U * dev g U‖ ≤ ‖dev f U‖^2 + ‖dev g U‖^2 := by
        rw [norm_mul]
        nlinarith only [sq_nonneg (‖dev f U‖-‖dev g U‖),sq_nonneg ‖dev f U‖,sq_nonneg ‖dev g U‖]
      apply (norm_integral_le_of_norm_le k (ae_of_all _ e)).trans
      rw [integral_add m q]
      exact add_le_add a.second d.second
    have v : dev (fun U => f U*g U) = fun U =>
        (dev f U*g 1 + f 1*dev g U) + dev f U*dev g U := by
      funext U; unfold dev; ring
    erw [v,integral_add (noise_int s ((i.mul continuous_const).add (continuous_const.mul j)))
      (noise_int s (i.mul j)),integral_add (noise_int s (i.mul continuous_const))
      (noise_int s (continuous_const.mul j)),integral_mul_const,integral_const_mul,two_mul]
    apply (norm_add_le ..).trans
    refine add_le_add ((norm_add_le ..).trans ?_) p
    rw [norm_mul,norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (d.small _)).trans a.first)
      ((mul_le_of_le_one_left (norm_nonneg _) (a.small _)).trans d.first)
  refine (integral_mono (noise_int s ((dev_ct (a.ct.mul d.ct)).norm.pow 2))
    (k.const_mul _) (dev_mul a d)).trans ?_
  rw [integral_const_mul,integral_add m q]
  exact mul_le_mul_of_nonneg_left (add_le_add a.second d.second) (by norm_num)

#print axioms entry_ct
#print axioms noise_int
#print axioms single_noise
#print axioms moment_entry
#print axioms moment_one
#print axioms dev_ct
#print axioms dev_mul
#print axioms NoiseMoment.nonneg
#print axioms NoiseMoment.mul

end YMCS.Marked.XJ.Match.Compatible
