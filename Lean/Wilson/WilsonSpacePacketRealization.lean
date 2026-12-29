import WilsonSpacePacketReading
/-!
# Realization of the integral operator by Wilson vectors
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

open scoped ENNReal
variable {s t θ : ℝ} {p q : ℕ}

variable (d : ∀ i j, IntegrableOn (W i j) (Set.Ioo 0 1)) 
  {f j : ℝ → ℂ}
variable [CompleteSpace E]
open Time
variable {N : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N i)}
    {k : ℕ} (r : MatrixLimit N b k C θ W)


lemma reading_integrable {K : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 clock) (hj : MemLp j 2 clock) (h : MemLp K 2 both) :
    Integrable (fun x => conj (f x.1) * j x.2 * K x) both := by
  refine ((tens_L2 hf hj).star.integrable_mul h).congr ?_
  filter_upwards with x
  change conj (f x.1 * conj (j x.2)) * K x = _
  rw [map_mul,starRingEnd_self_apply]

include u

include d in
theorem Represents.identify (p q : ℕ)
    (hf : MemLp f 2 clock) (hj : MemLp j 2 clock)
    (h : MemLp (block W p q) 2 both) :
    reading (block W p q) f j = ⟪smear φ q f,smear φ p j⟫_ℂ := by
  rw [reading,Represents.smear_pair u d q p hf hj]
  exact integral_prod _ (reading_integrable hf hj h)

include r

theorem Represents.read_limit (p q : ℕ) (lt : θ < 1)
    (f j : Lp ℂ 2 clock) :
    reading (block W p q) f j =
      ⟪u.source r.integrable q f,u.source r.integrable p j⟫_ℂ :=
  u.identify r.integrable p q (Lp.memLp f) (Lp.memLp j) (block_L2 r p q lt)

#print axioms reading_integrable
#print axioms Represents.identify
#print axioms Represents.read_limit
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
