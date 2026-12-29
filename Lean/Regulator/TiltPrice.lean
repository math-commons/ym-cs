import TiltPacket
import GibbsNormalize
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

variable {X : Type} [TopologicalSpace X] {S : Set X}
  {P Q : X → ℂ} {o : X} {u v ξ : ℂ} {ε c K : ℝ} {d : ℕ}
open MeasureTheory Gibbs
variable [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {f h : X → ℝ}

lemma increase (win : Window ν S) (p : Continuous f) (q : Continuous h)
    (s : ∀ x ∈ S, f x - h x ≤ c) :
    part ν f ≤ Real.exp c * part ν h := by
  rw [part,part,← integral_const_mul]
  refine integral_mono_ae (win.int p.rexp) ((win.int q.rexp).const_mul _) ?_
  filter_upwards [win.full] with x hx
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [s x hx]

lemma price (win : Window ν S) (p : Continuous f) (q : Continuous h)
    (s : ∀ x ∈ S, |f x - h x| ≤ c) :
    |Real.log (part ν f) - Real.log (part ν h)| ≤ c :=
  Ratio.logs ⟨increase win p q (fun x hx => (abs_le.mp (s x hx)).2),
    increase win q p (fun x hx => by linarith only [(abs_le.mp (s x hx)).1])⟩
    (win.pos p) (win.pos q)

/-- The division by the sheet count occurs before integration. Use the
same probability law for the two downstairs pressures. -/
lemma scaled_price (win : Window ν S) (p : Continuous f) (q : Continuous h)
    (b : 0 < d) (s : ∀ x ∈ S, |(d:ℝ)*f x - h x| ≤ c) :
    |(d:ℝ) * Real.log (part ν f) -
      d * Real.log (part ν (fun x => h x / d))| ≤ c := by
  have v : (0:ℝ) < d := by positivity
  have u (x : X) (w : x ∈ S) : |f x - h x / d| ≤ c / d := by
    rw [le_div_iff₀' v,← abs_of_pos v,← abs_mul,mul_sub,
      abs_of_pos v,mul_div_cancel₀ _ v.ne']
    exact s x w
  rw [← mul_sub,abs_mul,abs_of_pos v]
  exact (le_div_iff₀' v).mp (price win p (q.div_const _) u)

def along (r : ℝ) (P : X → ℂ) : X → ℝ := fun x => tilt r (P x)

omit [OpensMeasurableSpace X] [MeasurableSpace X] in
lemma along_cont (r : ℝ) (p : Continuous P) : Continuous (along r P) := by
  unfold along tilt
  fun_prop

end TiltDisk
end YMCS.SignedCover
end
