import CrossTracePolynomial

/-!
# Removing the polynomial approximation in the signed measure
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.CrossTrace
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}

variable {e : v = r+1+s} {o : t = n+1+r} {q : u = t+1+v}
variable {X Y : Tests a b r m}

def raw (β : ℝ) (l : ℕ) (f g : Probe a b r) :=
  ∫ U, density β l U * f (early (N:=rect a b r r) (count a b r r) U) *
    conj (g (late (N:=rect a b r r) (count a b r r) U)) ∂prior (rect a b r r)

lemma mixed_limit (v : 0 ≤ β) (l : ℕ) (e : (N 2).val = r+1+r+1)
    {f g : Interior N r → ℂ} (p : Continuous f) (q : Continuous g) :
    Tendsto (fun j => mixedEntry e β j l f g) atTop
      (𝓝 (∫ U, density β l U * f (early e U) * conj (g (late e U)) ∂prior N)) := by
  obtain ⟨B,h⟩ := isCompact_univ.exists_bound_of_continuousOn p.continuousOn
  obtain ⟨C,u⟩ := isCompact_univ.exists_bound_of_continuousOn q.continuousOn
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Torus.Field N => ‖(dirac U).det ^ l‖ * B * C)
  · intro j
    have y : Continuous (charge (N:=N) β j l) :=
      ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
        (dirac_continuous.matrix_det.pow l))
    exact ((y.measurable.mul (p.measurable.comp (early_meas e))).mul
        (Complex.continuous_conj.measurable.comp (q.measurable.comp (late_meas e)))).aestronglyMeasurable
  · exact (((dirac_continuous.matrix_det.pow l).norm.mul_const B).mul_const C
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro j
    filter_upwards with U
    have d := h (early e U) (Set.mem_univ _)
    rw [charge,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (polynomial_pos v _ U).le]
    exact mul_le_mul (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound v _ _))
      d (norm_nonneg _) (norm_nonneg _)) (u _ (Set.mem_univ _)) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans d))
  filter_upwards with U
  simp only [density,determinant,Int.natAbs_natCast,charge]
  exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (polynomial_limit β U)).mul_const _).mul_const _).mul_const _

lemma approx_limit (v : 0 ≤ β) (l : ℕ) {f g : Probe a b r}
    (p : Continuous f) (q : Continuous g) :
    Tendsto (fun j => approx β j l f g) atTop (𝓝 (raw β l f g)) :=
  mixed_limit v l (count a b r r) p q

set_option maxHeartbeats 1000000 in
theorem signed (p : 0 ≤ β) (l : ℕ)
    (e : v = r+1+s) (o : t = n+1+r) (q : u = t+1+v)
    (x : ∀ i, Continuous (X i)) (y : ∀ i, Continuous (Y i)) :
    comparison e o q X Y 1 (raw β l) (raw β l) (raw β l) := by
  refine Cross.limit (L:=atTop (α:=ℕ)) (ρ':=fun _ => 1)
    (E':=fun j i k => approx β j l (duo e o q (Y k) (X i)) (duo e o q (X i) (Y k)))
    (A':=fun j i k => approx β j l (earlyPart e (X i)) (earlyPart e (X k)))
    (B':=fun j i k => approx β j l (latePart o (X i)) (latePart o (X k)))
    (C':=fun j i k => approx β j l (earlyPart e (Y i)) (earlyPart e (Y k)))
    (D':=fun j i k => approx β j l (latePart o (Y i)) (latePart o (Y k)))
    tendsto_const_nhds ?_ ?_ ?_ ?_ ?_ (.of_forall fun j => polynomial p j l e o q x y)
  · exact fun i k => approx_limit p l (duo_cont (y k) (x i)) (duo_cont (x i) (y k))
  · exact fun i k => approx_limit p l (early_cont (x i)) (early_cont (x k))
  · exact fun i k => approx_limit p l (late_cont (x i)) (late_cont (x k))
  · exact fun i k => approx_limit p l (early_cont (y i)) (early_cont (y k))
  · exact fun i k => approx_limit p l (late_cont (y i)) (late_cont (y k))

#print axioms mixed_limit
#print axioms approx_limit
#print axioms signed

end YMCS.Marked.CrossTrace
