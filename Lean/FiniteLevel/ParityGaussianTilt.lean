import ParityGaussianDerivative
/-!
# A polynomial tilt in the independent copy
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma linear_tilt (L K : Twin E →L[ℝ] ℝ) :
    Separated (fun t : ℝ => fun z : Twin E => L z + t * K z) := by
  have q : Poly (fun t : ℝ => t) := Poly.lin (ContinuousLinearMap.id ℝ ℝ)
  have w : Separated (fun _ : ℝ => fun z : Twin E => L z) := by
    simpa only [one_mul] using (Separated.atom (Poly.const (E:=ℝ) 1) (Poly.lin L))
  exact w.add (Separated.atom q (Poly.lin K))

theorem Poly.tilt {f : E → ℝ} (h : Poly f) :
    Separated (fun t : ℝ => fun z : Twin E => f (z.ofLp.1 + t • z.ofLp.2)) := by
  induction h with
  | const c =>
    simpa only [one_mul] using (Separated.atom (Poly.const (E:=ℝ) 1) (Poly.const (E:=Twin E) c))
  | lin L =>
    simp only [map_add,map_smul,smul_eq_mul]
    exact linear_tilt (L.comp (WithLp.fstL 2 ℝ E E)) (L.comp (WithLp.sndL 2 ℝ E E))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

def tilted (f : E → ℝ) (a : E) (t : ℝ) (z : Twin E) :=
  f (z.ofLp.1 + t • z.ofLp.2) * (⟪a,z.ofLp.2⟫ - t * ⟪a,z.ofLp.1⟫)

def variation (f : E → ℝ) (a : E) (z : Twin E) :=
  fderiv ℝ f z.ofLp.1 z.ofLp.2 * ⟪a,z.ofLp.2⟫ - f z.ofLp.1 * ⟪a,z.ofLp.1⟫

lemma separated_tilt {f : E → ℝ} (h : Poly f) (a : E) : Separated (tilted f a) := by
  have w := linear_tilt ((innerSL ℝ a).comp (WithLp.sndL 2 ℝ E E))
    (-((innerSL ℝ a).comp (WithLp.fstL 2 ℝ E E)))
  apply h.tilt.mul
  simpa only [ContinuousLinearMap.comp_apply,neg_apply,mul_neg,← sub_eq_add_neg] using! w

lemma derivative_tilt {f : E → ℝ} (h : Poly f) (a : E) (z : Twin E) :
    HasDerivAt (fun t => tilted f a t z) (variation f a z) 0 := by
  let x := z.ofLp.1
  let y := z.ofLp.2
  have k : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)
  have g := (h.diff (x + (0:ℝ) • y)).hasFDerivAt.comp_hasDerivAt 0 k
  have l := ((hasDerivAt_id' (0:ℝ)).mul_const ⟪a,x⟫).const_sub ⟪a,y⟫
  simpa only [tilted,variation,Function.comp_def,x,y,zero_smul,add_zero,one_mul,
    zero_mul,sub_zero,mul_neg,← sub_eq_add_neg] using! g.fun_mul l

end
#print axioms Poly.tilt
#print axioms separated_tilt
#print axioms derivative_tilt
end YMCS.Curvature.Block.Matching
end
