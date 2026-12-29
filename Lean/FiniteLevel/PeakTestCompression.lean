import PeakTestBudget
/-!
# Remove the volume-dependent remainder before changing grid
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

lemma continuous_pairing :
    Continuous (fun a : (Axis → Uniform M) × (Axis → Uniform M) => pairing 1 a.1 a.2) := by
  simp only [pairing_sum zero_lt_one,one_pow,one_mul]
  fun_prop

theorem CurrentEstimate.bounded_compression (z : CurrentEstimate paths A₀ R J)
    (hr : 0 < R) (f : ChartFloor A₀ t c) (ht : 0 < t) (hc : 0 ≤ c) (hk : 0 ≤ K)
    (a : Matched P paths K) (sym : SymmetricForm P 1) (p : Bounded E) :
    c * pairing 1 (rawCurl 1 E) (rawCurl 1 E) ≤ form P 1 (rawCurl 1 E) (rawCurl 1 E) := by
  have l₀ : Tendsto (fun h => testCost M K J*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=testCost M K J)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0)))
  have l₁ := p.limit
  have l₂ := (P.continuous_of_finiteDimensional.tendsto _).comp l₁
  have l₃ := (continuous_pairing.tendsto _).comp (l₁.prodMk_nhds l₁)
  have l₄ := (continuous_pairing.tendsto _).comp (l₂.prodMk_nhds l₁)
  rw [← add_zero (form _ _ _ _)]
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul l₃) (l₄.add l₀)
  have d : 0 < min (1/12) (min (R/60) (t/3)) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds d)] with h hh sm
  obtain ⟨s₁,s₂,s₃⟩ := (lt_min_iff.mp (show h < _ from sm)).imp_right lt_min_iff.mp
  exact z.test f hc hk a sym p hh (by linarith) (by linarith) (by linarith)

#print axioms CurrentEstimate.bounded_compression

end YMCS.Peak.Lattice
