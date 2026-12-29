import PriceContinue
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

def Candidate (g : ℝ) (k : ℤ) (f : Period → ℝ) :=
  Growth f ∧ ∃ a : ℕ → ℝ, (∀ i, 0 < a i) ∧ Tendsto a atTop (𝓝[>] 0) ∧
    Profile a (truePrice a g k) g k f

def relative (f : Period → ℝ) (R : ℝ) := slide f (-(f (refPeriod R)/R^3))

lemma read_change (f : Period → ℝ) (L : Period) (R : ℝ) :
    change f R L = exp (relative f R L) := by
  unfold change relative slide massVol
  rw [show (∏ i, L i) = L 0 * L 1 * L 2 by simp [Axis,Fin.prod_univ_three]]
  congr 1
  ring

lemma Cycles.move (u : Cycles f) (z : ℝ) : Cycles (slide f z) := by
  intro t x y p q b
  have s : massVol (cell t x y) = massVol (cell y t x) := by
    change t*x*y = y*t*x
    ring
  rw [slide,slide,u _ _ _ p q b,s]

lemma Candidate.thermal (s : Candidate g k f) (q : 0 < g) (R : ℝ) :
    Spectrum (relative f R) ∧ Cycles (relative f R) := by
  obtain ⟨_,a,p,v,w⟩ := s
  exact ⟨(w.spec p v q).move _,(w.cycles p v q).move _⟩

theorem Candidate.identify (s : Candidate g k f) (v : Candidate g k h) (q : 0 < g)
    (p : 0 < R) (u : 0 < b)
    (a : SmallAgree b (change f R) (change h R)) : Set.EqOn f h sizes := by
  have x : SmallAgree b (relative f R) (relative h R) := by
    intro L z e
    have m := a L z e
    rw [read_change,read_change] at m
    exact exp_injective m
  obtain ⟨i,j⟩ := s.thermal q R
  obtain ⟨r,t⟩ := v.thermal q R
  have y := x.global u i r j t
  refine s.1.identify v.1 p (fun L z => ?_)
  rw [read_change,read_change,y z]

end
end YMCS.Torus.ObservationGrid
