import ShellCompare
/-!
# Single-cube data at one depth with zero-mean singleton probes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}

open XJ.Match.Compatible XJ.Match.Compatible.Separated
variable {T θ δ η : ℝ} {u v w Y Z : ℂ}

def Shift (R δ F K ε : ℝ) (u : ℂ) : Prop :=
  ∃ t : StartMark 1, Arrival R δ F K ε t (fun _ => 0) ∧ t.read {0} = -u

lemma Shift.le (s : Shift R δ F K ε u) (h : 0 < δ)
    (b : decay δ F ≤ 1/2) (k : 1 ≤ K) (a : 0 ≤ ε) :
    ‖u‖ ≤ price 1 R δ F + ε * variation R δ F := by
  obtain ⟨t,r,q⟩ := s
  simpa only [q,sub_zero,norm_neg] using (r.control (by decide) h b k a).2.1 0

def Trial (d l F A B θ R δ K ε : ℝ) (Y Z w : ℂ) : Prop :=
  ∃ (t : StartMark 8) (v : Fin 8 → ℂ),
    Arrival R δ F K ε t v ∧ (∀ j, ‖t.read {j} - Y‖ ≤ ε) ∧ ‖t.read univ - Z‖ ≤ ε ∧
    ∃ (n : ℕ) (E : ℕ → ℝ) (a b : ℕ → ℂ) (u₁ u₂ : ℂ),
      Comparison d l F A B θ n E a b ∧
      Shift R δ F K ε u₁ ∧ Shift R δ F K ε u₂ ∧
      v 0 = u₁*u₂ + ∑ j ∈ range n, a j ∧ ‖(∑ j ∈ range n, b j) - w‖ ≤ ε

lemma Trial.first (s : Trial d l F A B θ R δ K ε Y Z w)
    (d₀ : 0 < d) (e : 2 ≤ l) (p : 0 < F) (c : 0 ≤ A) (g : 0 ≤ B)
    (t : 0 ≤ θ) (q : θ < 1) (h : 0 < δ) (small : decay δ F ≤ 1/2)
    (k : 1 ≤ K) (r : 0 ≤ ε) :
    ‖Y-w‖ ≤ ε + (price 8 R δ F + ε * variation R δ F) +
      (price 1 R δ F + ε * variation R δ F)^2 + comparisonCost A B θ/F + ε := by
  obtain ⟨m,v,arr,one,_,n,E₀,a,b,u₁,u₂,j,s₁,s₂,eq,approx⟩ := s
  have y := (arr.control le_rfl h small k r).2.1 0
  have z := one 0
  rw [norm_sub_rev] at z
  have x : ‖v 0 - ∑ i ∈ range n, a i‖ ≤ (price 1 R δ F + ε * variation R δ F)^2 := by
    rw [eq,add_sub_cancel_right,norm_mul,sq]
    exact mul_le_mul (s₁.le h small k r) (s₂.le h small k r) (norm_nonneg _)
      ((norm_nonneg _).trans (s₁.le h small k r))
  have combine {a b c : ℂ} {r t : ℝ} (u : ‖a-b‖ ≤ r) (v : ‖b-c‖ ≤ t) :
      ‖a-c‖ ≤ r+t := (norm_sub_le_norm_sub_add_norm_sub _ b _).trans (add_le_add u v)
  exact combine (combine (combine (combine z y) x)
    (j.total_error d₀ e p c g t q)) approx

#print axioms Shift.le
#print axioms Trial.first

end YMCS.Marked.FiniteLevel.MixedUV.Shell
