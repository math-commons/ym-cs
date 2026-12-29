import RestrictedStep
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical

namespace Comparison
open Cells Slice

/-- A common background for the complex, pure-gauge and paired weights. -/
structure Laws (M : Shape) where
  a : Field M → ℂ
  e : Field M → ℝ
  p : Field M → ℝ
  ia : Integrable a (prior M)
  ie : Integrable e (prior M)
  ip : Integrable p (prior M)

namespace Laws

def good (X : Laws M) := ∀ U, Pair (X.a U) (X.e U) (X.p U)

def start (M : Shape) (β : ℝ) (k : ℤ) : Laws M :=
  ⟨density β k,gauge β,paired β k,density_integrable _ _,gauge_integrable _,paired_integrable _ _⟩

lemma initial (M : Shape) (β : ℝ) (k : ℤ) : (start M β k).good :=
  fun U => Pair.make (gauge_pos _ _).le (paired_nonneg _ _ _) (Torus.bare β k U).le

def sub (X Y : Laws M) : Laws M :=
  ⟨fun U => X.a U - Y.a U,fun U => X.e U - Y.e U,fun U => X.p U - Y.p U,
    X.ia.sub Y.ia,X.ie.sub Y.ie,X.ip.sub Y.ip⟩

def out (X : Laws (fine l M)) (c : Cut l M) {s : ℝ} (hs : 0 ≤ s) : Laws M :=
  ⟨c.applyK s X.a,c.applyK s X.e,c.applyK s X.p,
    c.int_apply hs X.ia,c.int_apply hs X.ie,c.int_apply hs X.ip⟩

theorem holds {X : Laws (fine l M)} (h : X.good) (c : Cut l M) {s : ℝ} (hs : 0 ≤ s) :
    (X.out c hs).good := by
  intro V
  refine Pair.integrate ?_ (c.fiber hs X.ia V) (c.fiber hs X.ie V) (c.fiber hs X.ip V)
  intro U
  simp only [smul_eq_mul,Complex.real_smul]
  rw [mul_comm (c.K s U V : ℂ),mul_comm (c.K s U V) (X.e U),mul_comm (c.K s U V) (X.p U)]
  exact (h U).scale (c.nn s U V)

private theorem split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cut l M) {s : ℝ} (hs : 0 ≤ s)
    {f g : Field (fine l M) → E} (hf : Integrable f (prior (fine l M)))
    (hg : Integrable g (prior (fine l M))) (V : Field M) :
    (Cut.whole l M).applyK s f V - c.applyK s g V =
      (Cut.whole l M).applyK s (fun U => f U - g U) V + c.reject.applyK s g V := by
  let b := Cut.whole l M
  rw [Cut.applyK,Cut.applyK,Cut.applyK,Cut.applyK,
    ← integral_sub (b.fiber hs hf V) (c.fiber hs hg V),
    ← integral_add (b.fiber (f := fun U => f U - g U) hs (hf.sub hg) V) (c.reject.fiber hs hg V)]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    simp only [Cut.K,Cut.reject,Cut.whole,b,mul_one,smul_sub,mul_sub,sub_smul]
    abel

/-- The discarded density is advanced by the unrestricted kernel.
The newly rejected contribution is added once, with the same cut in
all three laws. This compares differences of the actual integrals. -/
theorem losses {X Y : Laws (fine l M)} (h : (X.sub Y).good) (k : Y.good)
    (c : Cut l M) {s : ℝ} (hs : 0 ≤ s) :
    ((X.out (Cut.whole l M) hs).sub (Y.out c hs)).good := by
  intro V
  simp only [sub,out]
  rw [split c hs X.ia Y.ia,split c hs X.ie Y.ie,split c hs X.ip Y.ip]
  exact (holds h (Cut.whole l M) hs V).add (holds k c.reject hs V)

theorem total_test {X : Laws M} (h : X.good)
    (w : Field M → ℝ) (hw : Measurable w) (lo : ∀ U, 0 ≤ w U) (hi : ∀ U, w U ≤ 1) :
    (∫ U, ‖X.a U‖ * w U ∂prior M)^2 ≤
      (∫ U, X.e U * w U ∂prior M) * ∫ U, X.p U * w U ∂prior M := by
  have b (U) : ‖w U‖ ≤ 1 := by rw [Real.norm_of_nonneg (lo _)]; exact hi _
  have a := X.ia.mul_bdd (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable
    (Eventually.of_forall fun U => by simpa using b U : ∀ᵐ U ∂prior M, ‖(w U:ℂ)‖ ≤ 1)
  have d := Pair.variation (fun U => (h U).scale (lo U)) a
    (X.ie.mul_bdd hw.aestronglyMeasurable (Eventually.of_forall b))
    (X.ip.mul_bdd hw.aestronglyMeasurable (Eventually.of_forall b))
  have e := d.bound
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at e
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (lo _)] using e

end Laws

end Comparison

end
end YMCS.Torus.Vacuum
