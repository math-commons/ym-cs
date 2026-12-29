import WindowSplit
/-! Spatial stability as the ratio of the displacement to the empty strip tends to zero. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}


def Witness (R h : ℤ) (ε B : ℝ) (P Q : ℂ) :=
  ∃ (N : Shape) (β : ℝ) (l r m : ℕ) (F : Fin 2 → Fin m → Field N → ℂ)
    (f : ℕ → ℝ), EvenBox N ∧ 1 ≤ β ∧ XJ.Cut N r ∧ 0 < m ∧
      Smear β l F R r f B ∧
      (∀ x y, ‖P-entry β l F h 0 1 x y‖ ≤ ε) ∧
      (∀ x y, ‖Q-entry β l F 0 0 1 x y‖ ≤ ε)

lemma Witness.estimate {ε B : ℝ} {P Q : ℂ} (w : Witness R h ε B P Q)
    (d : 1 ≤ n) (t : (n:ℤ)*|h| ≤ R) : ‖P-Q‖ ≤ 2*ε+2*B/n := by
  obtain ⟨_,_,_,_,_,_,_,a,b,u,g,s,p,q⟩ := w
  exact s.sharp a b u g d t 0 1 p q

theorem sharp_motion {α : Type} {l₀ : Filter α} {R h : α → ℤ} {P Q : α → ℂ}
    (room : ∀ n : ℕ, ∀ᶠ i in l₀, (n:ℤ)*|h i| ≤ R i)
    (test : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ᶠ i in l₀, Witness (R i) (h i) ε B (P i) (Q i)) :
    Tendsto (fun i => P i - Q i) l₀ (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨B,w⟩ := test (ε/4) (by positivity)
  obtain ⟨n,z⟩ := exists_nat_gt (max 1 (4*B/ε))
  obtain ⟨s,t⟩ := max_lt_iff.mp z
  have hn : 1 ≤ n := by exact_mod_cast s.le
  have y : 2*B/n < ε/2 := by
    rw [div_lt_iff₀ (show (0:ℝ)<n by linarith)]
    linarith only [(div_lt_iff₀ e).mp t]
  filter_upwards [room n,w] with i a b
  rw [dist_zero_right]
  exact (b.estimate hn a).trans_lt (by linarith)

#print axioms Witness.estimate
#print axioms sharp_motion

end YMCS.Torus.WilsonLoop.Time.Separation

