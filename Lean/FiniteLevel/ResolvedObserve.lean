import ResolvedRank
/-!
# Connected moments of actual Wilson loops on a fixed physical observation grid
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
variable {l : ℕ+} {k : ℤ} {τ F V : ℝ}


def signal (l : ℕ+) (τ : ℝ) (k : ℤ) (F : ℝ) (f : Field N → ℝ) (P : ℂ[X]) (n : ℕ) :=
  (observed l τ k n F N).normalizedProbe (value f P)

def pair (l : ℕ+) (τ : ℝ) (k : ℤ) (F : ℝ) (f : Field N → ℝ) (s i j n : ℕ) :=
  signal l τ k F f (X^(i+1+(s+j))) n -
    signal l τ k F f (X^(i+1)) n * signal l τ k F f (X^(s+j)) n

structure Correlators (l : ℕ+) (τ : ℝ) (k : ℤ) (F : ℝ) (f : Field N → ℝ) : Prop where
  polynomials : ∀ P, Tendsto (signal l τ k F f P) atTop
    (𝓝 (read f (limitValue l τ k N F) P))
  connected : ∀ s i j, Tendsto (pair l τ k F f s i j) atTop
    (𝓝 (row f (limitValue l τ k N F) s i j))
  independent : ∀ s, LinearIndependent ℂ (row f (limitValue l τ k N F) s)
  seen : ∀ P : ℂ[X], (∀ c, P ≠ C c) →
    ∃ᶠ n : ℕ in atTop, read f (limitValue l τ k N F) (P*X^n) ≠
      read f (limitValue l τ k N F) P * moment f (limitValue l τ k N F) n

theorem observe (b : Canonical.Family l τ k V) (i : 0 < F) (w : Forest.count N ≤ V*F^3)
    (h : Continuous f) (u : Nonatomic f) : Correlators l τ k F f := by
  obtain ⟨a,_,t⟩ := (b N).2 F i w
  have p (P : ℂ[X]) :
      Tendsto (signal l τ k F f P) atTop (𝓝 (read f (limitValue l τ k N F) P)) := by
    have m := value_cont h P
    obtain ⟨U,_,v⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty m.norm.continuousOn
    exact t _ m.measurable ⟨_,fun x => v (Set.mem_univ x)⟩
  have r := detects h u (show Normalized (limitValue l τ k N F) from a)
  exact ⟨p,fun _ _ _ => (p _).sub ((p _).mul (p _)),r.rank h a,fun _ v => r.connect h a v⟩

#print axioms observe

end YMCS.Resolved
