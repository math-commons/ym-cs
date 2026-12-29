import VariationalTest
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


variable {β τ : ℝ} {C : Schur.Cov (Cells.fine l M)}
  {A : Field (Cells.fine l M) → ℝ}


lemma velocities {w : Space M} {u : Tangent M} (h : components (vel w) = components u) :
    w = axes (components u) := by
  rw [← h]
  funext e i
  simp [axes,components,vel,color_algebra]

/-- No zero-cost vertical secant can survive on the compact tree. -/
theorem vertical (r : Schur.History (Cells.fine l M) β C) (ht : 0 < τ)
    (ha : expands A β C) (hz : A 1 = 0)
    {V : ℝ → Field M} {v : Tangent M} (hv : atIdentity V v)
    {U : ℝ → Field (Cells.fine l M)} {u : Tangent (Cells.fine l M)} (hu : atIdentity U u)
    {t s : ℕ → ℝ} {x : ℕ → Space (Cells.fine l M)}
    {w : Space (Cells.fine l M)}
    (hs : Tendsto s atTop (𝓝 0)) (ns : ∀ n, s n ≠ 0)
    (hi : Tendsto (fun n => (s n)⁻¹ * t n) atTop (𝓝 0))
    (hx : Tendsto (fun n => (s n)⁻¹ • x n) atTop (𝓝 w))
    (tree : ∀ᶠ n in atTop, OnTree l M (lift (x n)))
    (best : ∀ᶠ n in atTop, charge l M β τ A (V (t n)) (lift (x n)) ≤
      charge l M β τ A (V (t n)) (U (t n))) : w = 0 := by
  obtain ⟨sl,e⟩ := test hv hu ha hs ns hi hx tree best
  rw [zero_smul,zero_smul] at e
  have s0 := tree_tangent (const_jet _) (Eventually.of_forall fun _ => tree_one l M)
  have a := velocities (joint_unique r ht sl s0 e (joint_zero r ht ha hz))
  rw [a]
  funext e i
  simp [axes,components,color]

theorem isolated (r : Schur.History (Cells.fine l M) β C) (ht : 0 < τ)
    (ha : expands A β C) (hz : A 1 = 0) :
    ∀ᶠ x in 𝓝 (0:Space (Cells.fine l M)), OnTree l M (lift x) →
      charge l M β τ A 1 (lift x) ≤ charge l M β τ A 1 (lift 0) → x = 0 := by
  by_contra fail
  push Not at fail
  obtain ⟨x,hx,h⟩ := exists_seq_forall_of_frequently fail
  have ne (n) := (h n).2.2
  obtain ⟨w,φ,hw,hφ,hh⟩ := FiniteMin.directions ne
  let s (n) := ‖x (φ n)‖
  have hs : Tendsto s atTop (𝓝 0) := by
    have a := (hx.comp hφ).norm
    rw [norm_zero] at a
    exact a
  have he : w = 0 := by
    refine vertical r ht ha hz (const_jet _) (const_jet _) (t := fun _ => 0)
      (x := x ∘ φ) hs (fun _ => norm_ne_zero_iff.mpr (ne _)) ?_ hh
      (Eventually.of_forall fun n => (h (φ n)).1) ?_
    · simp
    · exact Eventually.of_forall fun n => by
        simpa only [lift_zero,Function.comp_apply] using (h (φ n)).2.1
  rw [he,norm_zero] at hw
  exact zero_ne_one hw

theorem chosen (r : Schur.History (Cells.fine l M) β C) (ht : 0 < τ)
    (ha : expands A β C) (hz : A 1 = 0) (hc : Continuous A) :
    ∃ m : Field M → Space (Cells.fine l M), (∀ V, OnTree l M (lift (m V))) ∧
      m 1 = 0 ∧ Tendsto m (𝓝 1) (𝓝 0) ∧
      Continuous (fun V => charge l M β τ A V (lift (m V))) ∧
      ∀ (U : ℝ → Field (Cells.fine l M)) u, atIdentity U u → (∀ t, OnTree l M (U t)) →
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ V, charge l M β τ A V (lift (m V)) ≤ charge l M β τ A V (U t) := by
  have e : OnTree l M (lift 0) := by rw [lift_zero]; exact tree_one _ _
  obtain ⟨m,hm,z,t,c,h⟩ := FiniteMin.local_choice (tree_closed l M) e
    (fun V x => charge l M β τ A V (lift x)) 1 (charge_near β τ hc) (isolated r ht ha hz)
  refine ⟨m,hm,z,t,c,?_⟩
  intro U u hu hU
  have k := identity_limit hu
  filter_upwards [(cont_coord.comp k).eventually h,k.eventually recover_near] with s hs he
  change OnTree l M (lift (coord (U s))) → ∀ V, charge l M β τ A V (lift (m V)) ≤
    charge l M β τ A V (lift (coord (U s))) at hs
  rw [he] at hs
  exact hs (hU s)

end
end YMCS.Torus.Vacuum
