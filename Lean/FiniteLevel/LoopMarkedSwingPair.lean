import LoopMarkedHalves

/-!
# Simultaneous variation on two separately anchored lists and two local targets
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n j : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)


variable (K₁ : Fin j → Series K) (R₁ : Fin n → Prop) (R₂ : Fin j → Prop)
    (y k z₁ : ℝ) (src : ExactSource s E t b ε δ G) (w : UnitRows p hσ a S)
variable (q₁ : Fin j → Site (fine l M)) (R₀ R₁' : Series K)

include u c src w in
theorem pair_variation [Countable J]
    (a₀ : ∀ x, demand hσ a F q x + demand hσ a K₁ q₁ x ≤ quota s/2)
    (d : Real.exp 8 * (cost (incoming hσ a o) R₀ + cost (incoming hσ a o) R₁') ≤ quota s/2)
    (hy : |y| ≤ 1) (hk : |k| ≤ 1) (hz : |z₁| ≤ 1) :
    ∃ Y : Series J, cost (outgoing p hσ o) Y ≤
        (|z₁| + |y| * |k|) * (1048576*ε/δ)^2 ∧
      ∀ r : Here E e t b, ev r.x Y =
        relativeMass e S ((∑ i, F i) + y • ∑ i, K₁ i) (k • R₀ + z₁ • R₁') s G ε δ r -
        relativeMass e S (∑ i, F i) (k • R₀) s G ε δ r := by
  obtain ⟨Y,h,f⟩ := variation p e u c hσ a S (Fin.append F K₁) (Fin.append q q₁) o
    (pair R₀ R₁') (latter n j) (latter 1 1) y k z₁ src w
    (fun x => by rw [split_demand]; exact a₀ x) (by rw [pair_cost]; exact d) hy hk hz
  refine ⟨Y,h,?_⟩
  simpa only [pair_sum,split_sum,one_smul,zero_smul,add_zero] using f

lemma allowance_nn : 0 ≤ allowance hσ a R o s := by
  rw [allowance]
  exact div_nonneg (mul_nonneg (by positivity) (SpatialCost.nonneg _ _))
    (zero_le_one.trans quota_one)

lemma pair_scaled :
    ∃ R' : Series K, Real.exp 8 * cost (incoming hσ a o) R' ≤ quota s / 4 ∧
        (2 * allowance hσ a R o s) • R' = R := by
  obtain ⟨u,b,f,h,g⟩ := quota_rescale (s:=s) (incoming hσ a o) R
  refine ⟨(1/2:ℝ) • u⁻¹ • R,?_,?_⟩
  · rw [scaleCost,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    nlinarith
  rw [show allowance hσ a R o s = u from f.symm,← mul_smul,
    show 2*u*(1/2) = u by ring,g]

#print axioms pair_variation
#print axioms allowance_nn
#print axioms pair_scaled
end YMCS.Torus.WilsonLoop.Marked
