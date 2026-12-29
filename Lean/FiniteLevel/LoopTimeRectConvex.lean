import LoopTimeRectClock
/-!
# Finite interpolation before changing temporal lengths
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rectangle
variable {i : Box} {f g : Obs i} {d k m h q : ℤ}

abbrev Safe (f : Obs i) := XJ.Early (split i) f
abbrev Hot (i : Box) := 1 ≤ beta 1 i.mesh.a

def value (l : ℕ) (f : Obs i) := (expectation (beta 1 i.mesh.a) (l:ℤ) f).re
def sq (l : ℕ) (f : Obs i) := value l (twin f)

lemma safe_mul (p : Safe f) (s : Safe g) : Safe (f*g) :=
  ⟨p.1.mul s.1,fun U => congrArg₂ (· * ·) (p.2 U) (s.2 U)⟩

lemma value_shift (l : ℕ) (d : ℤ) (c : Continuous f) : value l (tr d f) = value l f :=
  congrArg Complex.re (stationary _ _ _ c)

lemma shift_mean (l : ℕ) (m d : ℤ) (p : Continuous f) (s : Continuous g) :
    value l (flip (tr m f) * tr d g) = value l (flip f * tr (m+d) g) := by
  rw [← value_shift l m ((flip_cont (tr_cont m p)).mul (tr_cont d s)),flip_tr,
    tr_mul,tr_tr,tr_tr,add_neg_cancel,tr_zero]

lemma bound_pair (l : ℕ) (a : Hot i) (p : Safe f) (s : Safe g) :
    2 * value l (flip f * g) ≤ sq l f + sq l g := by
  have h : ∀ j : Fin 2, XJ.Early (split i) (![f,g] j) := by
    intro j; fin_cases j
    · exact p
    · exact s
  exact midpoint (site_positive (l:=l) a ![f,g] h)

lemma interpolated (l : ℕ) (a : Hot i) (c : Continuous f)
    (b : ∀ t, m ≤ t → t ≤ k → Safe (tr t f)) {M : ℝ}
    (x : sq l (tr m f) ≤ M) (y : sq l (tr k f) ≤ M)
    (p : m ≤ d) (s : d ≤ k) : sq l (tr d f) ≤ M := by
  let D : ℕ → ℝ := fun n => sq l (tr (m+n) f)
  have r : D 0 ≤ M := by simpa only [D,Nat.cast_zero,add_zero] using x
  have z : D (k-m).toNat ≤ M := by
    simpa only [D,show m + (↑(k-m).toNat:ℤ) = k by omega] using y
  have v (n : ℕ) (g : n+2 ≤ (k-m).toNat) : 2 * D (n+1) ≤ D n + D (n+2) := by
    have t := bound_pair l a (b (m+n) (by omega) (by omega))
      (b (m+↑(n+2:ℕ)) (by omega) (by omega))
    rw [shift_mean _ _ _ c c] at t
    unfold D sq twin
    rw [shift_mean _ _ _ c c,
      show m+↑(n+1:ℕ)+(m+↑(n+1:ℕ)) = m+n+(m+↑(n+2:ℕ)) by omega]
    exact t
  have t := midpoint_maximum D r z v (d-m).toNat (by omega)
  simpa only [D,show m + (↑(d-m).toNat:ℤ) = d by omega] using t


end Rectangle
end Mixed

#print axioms Mixed.Rectangle.safe_mul
#print axioms Mixed.Rectangle.value_shift
#print axioms Mixed.Rectangle.shift_mean
#print axioms Mixed.Rectangle.bound_pair
#print axioms Mixed.Rectangle.interpolated

end YMCS.Torus.WilsonLoop.Time
