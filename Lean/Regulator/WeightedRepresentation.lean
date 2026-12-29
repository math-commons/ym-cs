import WeightedReadback

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} (P S : ∀ i, Map (M i) (M (i+1)))
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    {L K C d : ℝ} {h : ℕ}


variable (D : ∀ i, Domain (M i)) (scale : ℕ → ℝ)
    (f : ∀ i, Family (M (i+1)))


/-- Real discrepancy on arbitrary subsets of the disk. Only a representative
of the input is needed at each point. Neither it nor its frame has to be
chosen continuously. The same rows give both the values and the small bound. -/
theorem weighted_representation
    (onGrid : ∀ i, Set (RealAngles (M i)))
    (loss : ∀ i, RealAngles (M i) → ℝ)
    (pos : ∀ i ≤ N, 0 ≤ scale i)
    (mono : ∀ i j, i ≤ j → j ≤ N → scale i ≤ scale j)
    (hr : ρ ≠ 0)
    (close : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (budget : Window s A ε 0 L K C d h)
    (tests : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C d (pieceMap P j r h'))
    (initial : ∀ u ∈ onGrid 0, Scalar.fitsUnit u ∧ loss 0 u = 0)
    (step : ∀ i < N, Tracks (D i) (D (i+1)) ρ (S i) ∧
      Stored hs ρ ((L+1)*scale (i+1)) (f i) ∧ Invariant (D (i+1)) ρ (f i) ∧
      ReadsPoint (S i) 0 0 ∧ ∀ u ∈ onGrid (i+1), ∃ v ∈ onGrid i,
        ReadsPoint (S i) u v ∧ loss (i+1) u = loss i v + (rowSum (f i) u).re) :
    ∃ x : ∀ i, Family (M i), x 0 = 0 ∧ (∀ i, x (i+1) = (S i).run (x i) + f i) ∧
      ∀ i ≤ N, Stored hs ρ (K*scale i) (x i) ∧ Invariant (D i) ρ (x i) ∧
        ∀ u ∈ onGrid i, loss i u = (rowSum (x i) u).re := by
  let x : ∀ i, Family (M i) := Nat.rec (motive := fun i => Family (M i)) 0
    (fun i prev => (S i).run prev + f i)
  have eq (i : ℕ) : x (i+1) = (S i).run (x i) + f i := rfl
  have z : x 0 = 0 := rfl
  have zero {H : Shape} {u : RealAngles H} (h : Scalar.fitsUnit u) (j : Site H) :
      Scalar.value ((0 : Family H) j) u = 0 := by
    rw [Pi.zero_apply,← Scalar.read _ _ h,map_zero]
  have h₀ : Scalar.fitsUnit (0 : RealAngles (M 0)) := by intro j; simp
  have fit : fits hs (x 0) 0 := by rw [z]; intro j; simp [zeroCost]
  have inv : Invariant (D 0) ρ (x 0) := by
    rw [z]
    exact fun _ _ p j => (zero p.1 j).trans (zero p.2.1 j).symm
  have hb := weighted_discrepancy P S x D scale f pos mono hr close budget tests fit
    (show ∀ j, Scalar.value (x 0 j) 0 = 0 from fun j => zero h₀ j) inv
    (fun i hi => ⟨eq i,(step i hi).1,(step i hi).2.1,(step i hi).2.2.1⟩)
  refine ⟨x,z,eq,fun i hi => ⟨(hb i hi).1,(hb i hi).2,?_⟩⟩
  induction i with
  | zero =>
    intro u hu
    rw [(initial u hu).2,z]
    have r : rowSum (0 : Family (M 0)) u = 0 := by
      refine sum_eq_zero fun j _ => ?_
      exact zero (initial u hu).1 j
    rw [r,Complex.zero_re]
  | succ i ih =>
    intro u hu
    obtain ⟨_,_,_,a,b⟩ := step i hi
    obtain ⟨v,hv,r,w⟩ := b u hu
    have e := value_plus (S i) (x i) (f i) r
    rw [at_center _ _ a (hb i (Nat.le_of_succ_le hi)).1.2.1,zero_add] at e
    rw [w,eq,e,Complex.add_re,ih (Nat.le_of_succ_le hi) _ hv]

end
end YMCS.AnalyticHistory
