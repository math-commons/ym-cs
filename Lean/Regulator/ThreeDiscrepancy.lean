import CombinedRows

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} (P S : ∀ i, Map (M i) (M (i+1)))
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    {L K C d : ℝ} {h : ℕ}


variable (D : ∀ i, Domain (M i)) (β : ℕ → ℝ)
    (a e p : ∀ i, Family (M (i+1)))

/-- Chapter 5, formula (1b) with the fixed-length interval test.
The physical inputs are a common stationary recursion for the centered
loss and the three *new* integrated log rows, each of size L / β.
No estimate on earlier centered discrepancies is assumed. -/
theorem three_discrepancy
    (onGrid : ∀ i, Set (RealAngles (M i)))
    (loss : ∀ i, RealAngles (M i) → ℝ)
    (pos : ∀ i ≤ N, 0 < β i)
    (mono : ∀ i j, i ≤ j → j ≤ N → β j ≤ β i)
    (hr : ρ ≠ 0)
    (close : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (budget : Window s A ε 0 (2*L) K C d h)
    (tests : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C d (pieceMap P j r h'))
    (initial : ∀ u ∈ onGrid 0, Scalar.fitsUnit u ∧ loss 0 u = 0)
    (step : ∀ i < N, Tracks (D i) (D (i+1)) ρ (S i) ∧
      Prepared hs ρ (D (i+1)) (L/β (i+1)) (a i) ∧
      Prepared hs ρ (D (i+1)) (L/β (i+1)) (e i) ∧
      Prepared hs ρ (D (i+1)) (L/β (i+1)) (p i) ∧
      ReadsPoint (S i) 0 0 ∧ ∀ u ∈ onGrid (i+1), ∃ v ∈ onGrid i,
        ReadsPoint (S i) u v ∧ loss (i+1) u = loss i v +
          ((rowSum (a i) u).re - ((rowSum (e i) u).re + (rowSum (p i) u).re)/2)) :
    ∃ x : ∀ i, Family (M i), x 0 = 0 ∧
      (∀ i, x (i+1) = (S i).run (x i) + contrast (a i) (e i) (p i)) ∧
      ∀ i ≤ N, Prepared hs ρ (D i) (K/β i) (x i) ∧
        ∀ u ∈ onGrid i, loss i u = (rowSum (x i) u).re := by
  let f (i : ℕ) := contrast (a i) (e i) (p i)
  let w (i : ℕ) := (β i)⁻¹
  have hp (i) (h : i ≤ N) : 0 ≤ w i := (inv_pos.mpr (pos i h)).le
  have order (i j) (le : i ≤ j) (hj : j ≤ N) : w i ≤ w j :=
    by simpa [w,one_div] using one_div_le_one_div_of_le (pos _ hj) (mono i j le hj)
  have bound := weighted_representation P S D w f onGrid loss hp order hr close
    budget tests initial
  suffices z : ∃ x : ∀ i, Family (M i), x 0 = 0 ∧
      (∀ i, x (i+1) = (S i).run (x i) + f i) ∧
      ∀ i ≤ N, Stored hs ρ (K*w i) (x i) ∧ Invariant (D i) ρ (x i) ∧
        ∀ u ∈ onGrid i, loss i u = (rowSum (x i) u).re by
    obtain ⟨x,z,hx,g⟩ := z
    refine ⟨x,z,hx,fun i hi => ⟨⟨?_,(g i hi).2.1⟩,(g i hi).2.2⟩⟩
    rw [div_eq_mul_inv]
    exact (g i hi).1
  apply bound
  intro i hi
  obtain ⟨t,u,v,r,c,h⟩ := step i hi
  have q := contrast_bound u v r
  have b : 2*(L/β (i+1)) ≤ (2*L+1)*w (i+1) := by
    rw [div_eq_mul_inv]
    unfold w
    linarith only [show 0 ≤ (β (i+1))⁻¹ from hp _ hi]
  refine ⟨t,⟨fits_weaken (hs := hs) q.1.1 b,q.1.2⟩,q.2,c,fun y hy => ?_⟩
  obtain ⟨z,hz,m,j⟩ := h y hy
  exact ⟨z,hz,m,by rw [j,show f i = contrast (a i) (e i) (p i) from rfl,contrast_sum _ _ _ m.1]⟩

end
end YMCS.AnalyticHistory
