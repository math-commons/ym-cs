import WSignalDrop
/-!
# A single mode gives the gain and the one-step bound simultaneously at all early grid dates
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Time.Separation
variable {N : Shape} {k a : ℕ} {β θ γ c δ : ℝ} {u : ℤ}
  (p : Priced N β k a θ)

lemma prior_gain {n u j : ℕ} {f : ℕ → ℝ}
    (h : ∀ x, x+2 < n → 2*f (x+1) ≤ f x + f (x+2))
    (e : 0 < γ) (p : u < n/2) (g : γ < f u-f (n/2)) (a : j ≤ u) :
    γ < f j-f (n/2) := by
  have step (x : ℕ) (l : x ≤ u) : f (x+1) ≤ f x := by
    have m := slope_early h e p g l
    exact sub_nonneg.mp (pos_of_mul_pos_right (lt_trans (by positivity) m)
      (Nat.cast_nonneg _)).le
  have d (y : ℕ) (l : j ≤ y) (w : y ≤ u) : f y ≤ f j := by
    induction y, l using Nat.le_induction with
    | base => exact le_rfl
    | succ x _ ih => exact (step _ (by omega)).trans (ih (by omega))
  linarith only [g,d u a le_rfl]

def early (N : Shape) (β : ℝ) (k a : ℕ) (c γ : ℝ) (m : Index) :=
  ∀ j : ℕ, (j:ℝ) ≤ c*(N 2).val →
    γ < gain N β k a j m ∧
    2*γ < (N 2).val *
      ((signal N β k a j (wave m)).re - (signal N β k a (j+1:ℤ) (wave m)).re)

include p in
lemma propagate (e : 0 < γ) (l : δ < 1/2)
    (v : (u:ℝ)/(N 2).val ∈ Set.Icc c δ) (m : Index) (g : γ < gain N β k a u m) :
    early N β k a c γ m := by
  intro j a₀
  have y : 0 < ((N 2).val:ℝ) := by exact_mod_cast (N 2).pos
  have x := (le_div_iff₀ y).mp v.1
  have z := (div_lt_iff₀ y).mp (v.2.trans_lt l)
  have j₀ : j ≤ u := by exact_mod_cast a₀.trans x
  have hi : 2*u < (N 2).val := by
    exact_mod_cast (show 2*(u:ℝ) < (N 2).val by linarith)
  obtain ⟨s,w⟩ := p.box 2
  unfold endIndex at w
  let f := fun r : ℕ => (signal N β k a r (wave m)).re
  have h : ∀ r, r+2 < (N 2).val → 2*f (r+1) ≤ f r + f (r+2) := by
    intro r t
    simp only [f,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    exact adjacent p _ (by omega) (by omega)
  have z : u.toNat < (N 2).val/2 := by omega
  have r : γ < f u.toNat - f ((N 2).val/2) := by
    rw [gain] at g
    dsimp only [f]
    rwa [show (u.toNat:ℤ)=u by omega, show (((N 2).val/2:ℕ):ℤ)=(N 2).val/2 by omega]
  have t := prior_gain h e z r (show j ≤ u.toNat by omega)
  have s := slope_early h e z r (show j ≤ u.toNat by omega)
  rw [gain,show ((N 2).val:ℤ)/2=↑((N 2).val/2:ℕ) by omega]
  refine ⟨t,?_⟩
  simpa only [f,Nat.cast_succ] using s

#print axioms prior_gain
#print axioms early
#print axioms propagate
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
