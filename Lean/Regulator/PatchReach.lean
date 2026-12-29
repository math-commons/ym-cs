import LocalComposition

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

open Cells Prediction LatticePaths Schur.Estimate AbsoluteComposition
variable {Γ Y : Type*} [PseudoMetricSpace Y]

/-- Distances may be measured on a periodic quotient with short
periods. Measure the bound h in output units. -/
theorem reach (a : Site M → Y) {h D : ℝ} (hp : 0 ≤ h)
    (hop : ∀ x i, dist (a x) (a (x + d M i)) ≤ h)
    {U V : Field M} (o : Y)
    (eq : ∀ x i, dist (a x) o ≤ D → U (x,i) = V (x,i))
    (x : Site M) (p : List Dir) (small : dist (a x) o + p.length*h ≤ D) :
    (links U).along x p = (links V).along x p := by
  induction p generalizing x with
  | nil => rfl
  | cons e p ih =>
    have back (i) : dist (a x) (a (x - d M i)) ≤ h := by
      rw [dist_comm]
      simpa using hop (x-d M i) i
    have d0 : dist (a x) (a (x + (links U).shift e)) ≤ h := by
      rcases e with ⟨i,b⟩
      cases b
      · exact hop _ _
      · simpa [links,sub_eq_add_neg,d] using back i
    have short : dist (a (x + (links U).shift e)) o + p.length*h ≤ D := by
      have v := dist_triangle (a (x + (links U).shift e)) (a x) o
      rw [dist_comm _ (a x)] at v
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at small
      linarith
    rw [Links.along,Links.along,show (links V).shift e = (links U).shift e from rfl,← ih _ short]
    congr 1
    rcases e with ⟨i,b⟩
    have nn : 0 ≤ p.length*h := by positivity
    cases b
    · exact eq x i (by simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at small; linarith)
    · simp only [links,if_true]
      apply congrArg Inv.inv
      simp only [links,if_true,← sub_eq_add_neg] at short
      exact eq _ _ (by linarith)

theorem predict_local (a : Site (fine l M) → Y)
    (hop : ∀ x i, dist (a x) (a (x + d _ i)) ≤ 1/l.val)
    {U V : Field (fine l M)} (y : Site M)
    (eq : ∀ x i, dist (a x) (a (start l y)) ≤ 13 → U (x,i) = V (x,i)) (i : Axis) :
    Vacuum.predict l M U (y,i) = Vacuum.predict l M V (y,i) := by
  have n : 0 < (l.val:ℝ) := by exact_mod_cast l.property
  have e (p : List Dir) (h : p.length ≤ 13*l.val) :
      (links U).along (start l y) p = (links V).along (start l y) p := by
    apply reach a (by positivity) hop _ eq
    rw [dist_self,zero_add,← mul_div_assoc,mul_one,div_le_iff₀ n]
    exact_mod_cast h
  have h (j : Seeds l) := e _ (staple_length l i j)
  have b := e (TreeQuotient.segment i l.val) (by simp [TreeQuotient.segment])
  apply Subtype.ext
  change prediction U (start l y) (grid l M).w (staple l i) (TreeQuotient.segment i l.val) =
    prediction V (start l y) (grid l M).w (staple l i) (TreeQuotient.segment i l.val)
  simp only [prediction,h,b]

lemma agree (ρ : ℝ) (f : Placement Γ M) {u v : Γ → ℝ}
    (e : Site M × Axis) (he : ∀ i, u (f e i) = v (f e i)) :
    linksOf (angles f ρ u) e = linksOf (angles f ρ v) e := by
  have h : angles f ρ u e = angles f ρ v e := by funext i; simp [angles,he]
  apply Subtype.ext
  exact congrArg (fun z => NormedSpace.exp (Vacuum.algebra z)) h

end
end YMCS.MeanSeries
