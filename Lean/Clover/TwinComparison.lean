import TwinGram
/-!
# Reflection comparison on the product probability space
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}
theorem mean_inequality {μ : Measure (Both N)} {a b d : Both N → ℂ}
    (p : Integrable a μ) (q : Integrable b μ) (r : Integrable d μ)
    (h : ∀ z, 2 * ‖a z‖ ≤ (b z).re + (d z).re) :
    2 * ‖∫ z, a z ∂μ‖ ≤ ‖∫ z, b z ∂μ‖ + ‖∫ z, d z ∂μ‖ := by
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have qb : Integrable (fun x => (b x).re) μ := q.re
  have rd : Integrable (fun x => (d x).re) μ := r.re
  rw [← integral_const_mul]
  refine (integral_mono (p.norm.const_mul _) (qb.add rd) (fun x => h x)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add qb rd]
  have m {f : Both N → ℂ} (i : Integrable f μ) :
      (∫ x, (f x).re ∂μ) ≤ ‖∫ x, f x ∂μ‖ := by
    exact (Complex.reCLM.integral_comp_comm i).le.trans (Complex.re_le_norm _)
  exact add_le_add (m q) (m r)

def integralC (k : ℤ) (F : Both N → ℂ) := ∫ U, detPair k U * (F U:ℂ) ∂law N



variable (c : Cut N)

theorem integrate {f : Both N → ℂ} (h : Continuous f) :
    (∫ W, f W ∂law N) =
      ∫ B, ∫ U, ∫ V, f (splice c B U V) ∂law N ∂law N ∂law N := by
  letI : SecondCountableTopology (Both N) := by infer_instance
  letI : BorelSpace (Both N) := by infer_instance
  letI : BorelSpace (Both N × Both N) := by infer_instance
  letI : SecondCountableTopology (Both N × Both N) := by infer_instance
  have i : Integrable f (law N) :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have b : Continuous (fun p : Both N × Both N × Both N => f (splice c p.1 p.2.1 p.2.2)) :=
    h.comp (splice_cont c continuous_fst continuous_snd.fst continuous_snd.snd)
  have d := b.integrable_of_hasCompactSupport (μ := (law N).prod ((law N).prod (law N)))
    (.of_compactSpace _)
  rw [← Momentum.rearranged (splice_law c) i,integral_prod _ d]
  refine integral_congr_ae (ae_of_all _ fun B => ?_)
  have a : Continuous (fun p : Both N × Both N => f (splice c B p.1 p.2)) :=
    h.comp (splice_cont c continuous_const continuous_fst continuous_snd)
  exact integral_prod _ (a.integrable_of_hasCompactSupport (.of_compactSpace _))


def condC (k : ℤ) (F : Both N → ℂ) (B : Both N) :=
  ∫ U, ∫ V, detPair k (splice c B U V) * (F (splice c B U V):ℂ) ∂law N ∂law N

lemma totalC (k : ℤ) {F : Both N → ℂ} (h : Continuous F) :
    integralC k F = ∫ B, condC c k F B ∂law N :=
  integrate c ((det_cont k).mul h)

lemma condC_int (k : ℤ) {F : Both N → ℂ} (h : Continuous F) :
    Integrable (condC c k F) (law N) := by
  letI : SecondCountableTopology (Both N) := by infer_instance
  letI : BorelSpace (Both N) := by infer_instance
  letI : BorelSpace (Both N × Both N) := by infer_instance
  letI : SecondCountableTopology (Both N × Both N) := by infer_instance
  let f := fun p : (Both N × Both N) × Both N => splice c p.1.1 p.1.2 p.2
  have a : Continuous f := splice_cont c continuous_fst.fst continuous_fst.snd continuous_snd
  have z := (((det_cont k).comp a).mul (h.comp a)).integrable_of_hasCompactSupport (μ:=((law N).prod (law N)).prod (law N))
      (.of_compactSpace _)
  exact z.integral_prod_left.integral_prod_left


lemma condC_eq (k : ℤ) (B : Both N) {F f g : Both N → ℂ} {a : ℂ}
    (p : ∀ U V, F (splice c B U V) = a * (f U * conj (g V))) :
    condC c k F B = (a : ℂ) * gram c B k f g := by
  unfold condC gram
  simp_rw [p,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    integral_congr_ae (Filter.Eventually.of_forall fun V => by ring))

theorem comparisonC (k : ℤ) {F A D : Both N → ℂ} (p : Continuous F) (q : Continuous A)
    (r : Continuous D)
    (h : ∀ B, ∃ (f g : Both N → ℂ) (a : ℂ) (b : ℝ), Continuous f ∧ Continuous g ∧
       ‖a‖ ≤ b ∧ (∀ U V, F (splice c B U V) = a * (f U * conj (g V))) ∧
       (∀ U V, A (splice c B U V) = b * (f U * conj (f V))) ∧
       (∀ U V, D (splice c B U V) = b * (g U * conj (g V)))) :
    2 * ‖integralC k F‖ ≤ ‖integralC k A‖ + ‖integralC k D‖ := by
  rw [totalC c k p,totalC c k q,totalC c k r]
  refine mean_inequality (condC_int c k p) (condC_int c k q)
    (condC_int c k r) fun B => ?_
  obtain ⟨f,g,a,b,x,y,t,u,v,w⟩ := h B
  obtain ⟨e,_,_⟩ := arithmetic c B k x y
  rw [condC_eq c k B u,condC_eq c k B v,condC_eq c k B w,
     norm_mul,
     Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_add,mul_left_comm]
  exact mul_le_mul t e (by positivity) ((norm_nonneg a).trans t)



#print axioms comparisonC

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
