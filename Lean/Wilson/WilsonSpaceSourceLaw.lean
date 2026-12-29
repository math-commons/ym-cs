import WilsonSpaceSourceAverage
/-!
# The mesh average of every continuous spatial observable tends to Haar average
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)


lemma integral_avg (N : Shape) (f : C(Area,ℂ)) :
    (∫ v, avg N f v ∂areaLaw) = ∫ v, f v ∂areaLaw := by
  have e (x : Plane.Base N) :
      Integrable (fun v => f (chart N x + v) / (Fintype.card (Plane.Base N) : ℂ)) areaLaw :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show avg N f = fun v => ∑ x,
      f (chart N x + v) / (Fintype.card (Plane.Base N) : ℂ) from rfl,
    integral_finsetSum _ (fun x _ => e x)]
  simp_rw [integral_div,integral_add_left_eq_self]
  rw [sum_const,card_univ,nsmul_eq_mul]
  have p : (Fintype.card (Plane.Base N):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma avg_at (m : RefinesSpace N) (f : C(Area,ℂ)) (v : Area) :
    Tendsto (fun i => avg (N i) f v - avg (N i) f 0) atTop (𝓝 0) := by
  obtain ⟨y,h⟩ := m v
  have c := Continuous.tendstoUniformly (fun z x => f (x + z))
    (by change Continuous (fun p : Area × Area => f (p.2+p.1)); fun_prop) v
  refine Metric.tendsto_nhds.mpr ?_
  intro ε d
  filter_upwards [h.eventually (Metric.tendstoUniformly_iff.mp c _ (half_pos d))] with i e
  rw [dist_zero_right,← avg_move _ _ (y i)]
  exact (avg_perturb _ _ _ (fun x => (by rw [← dist_eq_norm];exact (e x).le))).trans_lt
    (half_lt_self d)

#print axioms integral_avg
#print axioms avg_at
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
