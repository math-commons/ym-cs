import ParityRadialGrowth
/-!
# A third cumulant comparison with polynomial prefactor
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι] {r : ℝ}
variable {f g : (ι → E) → ℝ} {A B : ℝ} {k j : ℕ}
open Curvature.Jet.Response
variable {h : (ι → E) → ℝ} {C : ℝ}

theorem Growth.joint (p : Growth h A 1) (q : Growth f B 1) (t : Growth g C 1) :
    let d := (Fintype.card ι:ℝ) * base E
    ThirdMoments (full ι E) h f g (A*d) (B*d) (C*d) := by
  let d := (Fintype.card ι:ℝ) * base E
  have pair {m n : ℝ} {u v : (ι → E) → ℝ} (x : Growth u m 1) (y : Growth v n 1) :
      Moment (full ι E) (fun X => u X * v X) (m*d*(n*d)) := by
    rw [show m*d*(n*d) = m*n*d^(1+1) by ring]
    exact (x.mul y).moment (by decide)
  have single {m : ℝ} {u : (ι → E) → ℝ} (x : Growth u m 1) :
      Moment (full ι E) u (m*d) := by simpa only [pow_one] using x.moment (by decide)
  refine ⟨single p,single q,single t,pair q t,pair p q,pair p t,?_⟩
  change Moment _ _ (A*d*(B*d)*(C*d))
  rw [show A*d*(B*d)*(C*d) = A*(B*C)*d^(1+(1+1)) by ring]
  exact (p.mul (q.mul t)).moment (by decide)

theorem Growth.truncate (p : Growth h A 1) (q : Growth f B 1) (t : Growth g C 1)
    (hr : 0 < r) (small : radiusLoss E (Fintype.card ι) r ≤ 1) :
    |third (product volume r) h f g - third (full ι E) h f g| ≤
      24 * radiusLoss E (Fintype.card ι) r * (A*B*C) * ((Fintype.card ι:ℝ)*base E)^3 := by
  exact ((product_cut E ι hr small).third_error (p.joint q t)).trans_eq (by ring)

#print axioms Growth.joint
#print axioms Growth.truncate
end YMCS.Conditioned
end
