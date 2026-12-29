import RealDisplacement

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)

variable (r : Tower (fine l M) β C A) (o : Schur.Orbit τ (fine l M) β C)
    (ht : 0 < τ) (ha : Regular A)


include r o ht ha

theorem critical :
    ∀ᶠ a in 𝓝 (0:Space M), score (physical B) (a,0) = 0 := by
  obtain ⟨q,hq,t⟩ := obtain_pair (strict_pair B r o ht ha)
  have hb := (Schur.history (tower_properties r).1).1
  filter_upwards [lifting.eventually (near_small hq),
    lifting.eventually (center_tree B),
    ((center_tends B).comp lifting).eventually (near_small hq).eventually_nhds]
    with a hV ht hU
  have m : IsLocalMin (fun x => physical B (a,x)) 0 := by
    filter_upwards [(at_displaced (B.center (lift a))).eventually hU] with X hx
    have best := (t _ _ hV hx (raw_tree ht X.ofLp)).1
    change bare l M τ (normalizedAction β A) (lift a) (B.center (lift a)) 0 ≤
      bare l M τ (normalizedAction β A) (lift a) (B.center (lift a)) X
    rw [as_charge hb,as_charge hb]
    change _ * charge _ _ _ _ _ _ (displace l M _ 0) ≤ _
    rw [still]
    exact mul_le_mul_of_nonneg_left best (by positivity)
  exact m.fderiv_eq_zero

theorem exact_response (v : Space2 l M) :
    Tendsto (fun t : ℝ =>
      2 * charge l M β τ A 1 (displace l M 1 (t • v).ofLp) / t^2)
      (𝓝[≠] 0) (𝓝 (β / l.val * block (physical B) 0 v v)) := by
  have hb := (Schur.history (tower_properties r).1).1
  have hz := (tower_properties r).2.2.1
  have reg := regular_physical B r o ht ha
  have a := Stationary.second (a := 0) reg (critical B r o ht ha).self_of_nhds v
  rw [Stationary.pairing] at a
  refine (a.const_mul (β/l.val)).congr' (Eventually.of_forall fun t => ?_)
  simp only [physical,lift_zero,center_one,as_charge hb]
  change _ * (2 * (_ - _ * charge _ _ _ _ _ _ (displace l M _ 0)) / _) = _
  rw [still,charge_one,hz,mul_zero,sub_zero]
  field_simp

omit r o ht ha in
/-- The actual normalized Hessian at the origin. The constants do not
depend on any earlier block or on the torus. -/
theorem normal_bounds (l : ℕ+) {τ : ℝ} (pos : 0 < τ) :
    ∃ m K : ℝ, 0 < m ∧ 0 < K ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Tower (fine l M) β C A → Schur.Orbit τ (fine l M) β C → Regular A →
    ∀ (B : Branch l M β τ A) (x : Space2 l M),
      m * ‖x‖^2 ≤ block (physical B) 0 x x ∧ block (physical B) 0 x x ≤ K * ‖x‖^2 := by
  obtain ⟨c,K,hc,hK,h⟩ := compact_free l pos
  refine ⟨l.val*c,l.val*K,by positivity,by positivity,?_⟩
  intro M β C A r o a B x
  have hb := (Schur.history (tower_properties r).1).1
  obtain ⟨Q,k,p,u⟩ := h M β C o A r _ _ (displaced_jet x)
    (Eventually.of_forall fun _ => raw_tree (tree_one l M) _)
  rw [norm_free,tendsto_nhds_unique k (exact_response B r o pos a x)] at p u
  have s : 0 < β / l.val := by positivity
  constructor
  · apply (mul_le_mul_iff_right₀ s).mp
    exact le_trans (le_of_eq (by field_simp)) p
  · apply (mul_le_mul_iff_right₀ s).mp
    exact le_trans u (le_of_eq (by field_simp))

end
end YMCS.Torus.Vacuum.Slice
