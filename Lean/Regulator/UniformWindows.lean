import WindowRemainder

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

open Filter Topology

/-- Choose the length and fraction of the analytic disk before
choosing the price of the new terms or the entering family. -/
theorem choose_window (s : ℝ) {A R C : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hc : 0 ≤ C) {d : ℕ → ℝ} (t : Tendsto d atTop (𝓝 0)) :
    ∃ h : ℕ, ∃ b : ℝ, 0 < h ∧ 0 < b ∧ ∀ σ, 0 < σ → σ ≤ b →
      σ ≤ 1 ∧ σ*R ≤ 1/2 ∧
        ∀ K₀ L, 0 ≤ K₀ → 0 ≤ L →
          Window s A (2*(σ*R)) K₀ L (4*exposure A h*(K₀+(L+1))) C (d h) h := by
  obtain ⟨h,K,η,p,w⟩ := window_choice s ha (K₀ := 0) le_rfl (L := 0) le_rfl hc d t
  let b := min 1 (min 1 η / (2*(R+1)))
  have e : 0 < b := by unfold b; positivity
  refine ⟨h,b,(w 0 le_rfl p.le).size,e,?_⟩
  intro σ a f
  have g := (le_div_iff₀ (by positivity : 0 < 2*(R+1))).mp (f.trans (min_le_right _ _))
  have y := w (2*(σ*R)) (by positivity) (by linarith [g.trans (min_le_right _ _)])
  refine ⟨f.trans (min_le_left _ _),by linarith [g.trans (min_le_left _ _)],?_⟩
  intro k l j z
  exact ⟨y.size,ha,y.drift,j,z,hc,le_rfl,y.small,y.shrink⟩

variable {s A R C : ℝ} {hs : 0 < s} {d : ℕ → ℝ}

/-- The iteration needs no testing of long nonlinear products. The
two comparisons at each actual step remain real identities on its
chosen domain. All estimates use the same disk. -/
theorem uniform_windows (hs : 0 < s) (ha : 0 ≤ A) (hR : 0 ≤ R)
    (hc : 0 ≤ C) (t : Tendsto d atTop (𝓝 0)) :
    ∃ h : ℕ, ∃ b : ℝ, 0 < h ∧ 0 < b ∧ ∀ σ, 0 < σ → σ ≤ b →
    ∀ K₀ L : ℝ, 0 ≤ K₀ → 0 ≤ L → ∃ K, ∀ {ρ : ℝ}, ρ ≠ 0 →
    ∀ {N : ℕ} {M : ℕ → Shape} (P S : ∀ i, Map (M i) (M (i+1))),
      (∀ i < N, AtScale hs A R σ (P i) (S i)) →
      (∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C (d h) (pieceMap P j r h')) →
    ∀ (x : ∀ i, Family (M i))
    (f : ∀ i, Family (M (i+1))) (z : ℕ → ℂ)
    (Z : ∀ i, InputValue (M (i+1)) → ℂ) (D : ∀ n, Domain (M n)),
    fits hs (x 0) K₀ → (∀ y, Scalar.value (x 0 y) 0 = 0) →
    Invariant (D 0) ρ (x 0) →
    (∀ i < N, fits hs (x i) K → Invariant (D i) ρ (x i) →
      x (i+1) = (S i).run (x i) + f i ∧ Tracks (D i) (D (i+1)) ρ (S i) ∧
      IntegralRow hs ρ L (f i) (z i) (Z i) ∧ Invariant (D (i+1)) ρ (f i)) →
    (∀ n ≤ N, Stored hs ρ K (x n) ∧ Invariant (D n) ρ (x n)) ∧
    ∀ i < N, ∀ u, Complex.exp ((dropped (S i) (x i) + z i) + total (x (i+1)) u) =
      Complex.exp (oldAt (S i) (x i) u) * Z i u := by
  obtain ⟨h,b,a,u,e⟩ := choose_window s ha hR hc t
  refine ⟨h,b,a,u,?_⟩
  intro σ p q k l i j
  obtain ⟨sm,small,w⟩ := e σ p q
  refine ⟨4*exposure A h*(k+(l+1)),?_⟩
  intro ρ hr N M P S steps tests x f z Z D
  exact windows P S (fun r g => (steps r g).comparison hR p sm small)
    x (w k l i j) tests f z Z D hr

end
end YMCS.AnalyticHistory
