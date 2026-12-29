import CutSandwich

/-!
# Pass the original cut matrices to the limiting thermal population
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] {n r : ℕ} {p : ι → ℝ}
  {P F D : ι → Matrix (Fin n) (Fin n) ℂ}
  {A : Matrix (Fin n) (Fin n) ℂ} {c v ε : ℝ} {w : ℕ → ℝ}

/-- A common trial operator is constructed by averaging. Entries beyond
the panel size can be padded with zeros. -/
theorem cover_trial (s : Cover p P F D c r) (a : Estimate p P v) (h : r ≤ n)
    (y : (avg p F).trace.re = 1) (z : 0 < ∑' i, w i)
    (f : avg p F = diagLaw n (fun i => w i / (∑' j, w j)))
    (k : bill p P D c v ≤ ε) : TrialLoss w r ε := by
  have u := diagonal_budget (avg_psd s.law s.positive) (avg_effect s.law s.bounded) s.budget
  refine ⟨_,n,u,h,?_⟩
  have m := (s.integrated a).trans k
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,y,f,diag_pair] at m
  simp only [← mul_div_assoc,← sum_div] at m
  exact (le_div_iff₀ z).mp (by linarith only [m])

def BandTest (w : ℕ → ℝ) (r : ℕ) (ε : ℝ) :=
  0 < (∑' i, w i) ∧ ∃ (ι : Type) (_ : Fintype ι) (n : ℕ)
    (U : FieldM ι (Fin n)), r ≤ n ∧ PositiveCuts U ∧
    avg (probability U) (posterior U) = diagLaw n (fun i => w i / (∑' j, w j)) ∧
    (GroupCost (probability U) (posterior U) r ε ∨
      ∃ (P D : FieldM ι (Fin n)) (c v : ℝ),
      Cover (probability U) P (posterior U) D c r ∧ Estimate (probability U) P v ∧
      bill (probability U) P D c v ≤ ε)

theorem BandTest.trial (b : BandTest w r ε) : TrialLoss w r ε := by
  obtain ⟨z,_,_,_,_,h,u,f,b'⟩ := b
  rcases b' with e|⟨_,_,_,_,s,a,k⟩
  · exact group_trial u e h z f
  exact cover_trial s a h (avg_mass u.law u.unit) z f k

open Torus.ObservationGrid Strip.Cutoff
variable {α prices : ℕ → ℝ} {g R x y t : ℝ} {k : ℤ} {H : Period → ℝ}
  {X : ℕ → ℝ}

def BandShape (α prices : ℕ → ℝ) (g : ℝ) (k : ℤ) (R t x y : ℝ) (r : ℕ) (ε : ℝ) :=
  ∃ T : Tower α prices g k R x y, ∃ᶠ i in atTop,
    LocalBand ((T.panel i).T ^ ticksAt α R t i) r ε

theorem BandShape.population (u : BandShape α prices g k R t x y r ε)
    (a : Profile α prices g k H) (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < R) (sx : 0 < x) (sy : 0 < y) (b : 0 < t)
    (h : HeatList (fun z => box H R z x y) X) :
    fraction X r t ≤ ε := by
  obtain ⟨T,l⟩ := u
  exact rest_fraction h b (trial_limit (T.data a j e q sx sy) h b (reading_limit j e q b)
    (l.mono fun i w => w.trial (div_pos (j i) q) _ (positive_ticks α R t i)))

#print axioms cover_trial
#print axioms BandTest.trial
#print axioms BandShape.population

end YMCS.Five.Exterior.Slab.Integrated
