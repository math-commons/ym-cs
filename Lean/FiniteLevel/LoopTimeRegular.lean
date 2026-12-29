import LoopTimeBounds
/-!
# A regulator-switching test with certified receding-distance error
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

open Transfer CommonTime
namespace Grid
variable {G : Grid ℕ} {l : ℕ} {z : ℕ → ℤ} {μ : ℝ} {S : Data}

def Rows := TestWord → ℕ → ℕ → ℝ

lemma curvature_cost {g f : ℕ → ℝ} {r : ℝ} (p : ∀ n, |g n - f n| ≤ r) (n : ℕ) :
    |secondDifference g n - secondDifference f n| ≤ 4*r := by
  have a := abs_le.mp (p n)
  have b := abs_le.mp (p (n+1))
  have c := abs_le.mp (p (n+2))
  rw [abs_le,secondDifference,secondDifference]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

def fromRows (G : Grid ℕ) (l : ℕ) (z : ℕ → ℤ) (R : Rows) (δ : ℕ → ℝ)
    (h : ∀ v, ∀ᶠ j in atTop, ∀ n, |R v j n - G.rowAt l z v j n| ≤ δ j)
    (p : Tendsto δ atTop (𝓝 0)) : G.Bounds l z where
  lower v n j := secondDifference (R v j) n - 4*δ j
  upper v n j := secondDifference (R v j) n + 4*δ j
  safe v := by
    filter_upwards [h v] with j d n
    have c := abs_le.mp (curvature_cost d n)
    unfold bent
    constructor <;> linarith only [c.1,c.2]
  precise v n := by
    have e := p.const_mul 8
    rw [mul_zero] at e
    exact e.congr fun _ => by ring

open MomentCap
def cappedRows (G : Grid ℕ) (l : ℕ) (z : ℕ → ℤ) (m : ℕ) : Rows :=
  fun v j n =>
    let w := retime (G.symClock j) (witness v).word
    (regular (G.beta j) l (radiusAt m (G.beta j))
      (read (G.loops j) (reverse w ++ move (n*z j) w))).re

variable {m : ℕ}

lemma capped_error (z : ℕ → ℤ) {j : ℕ}
    (a : Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) (v : TestWord) (n : ℕ) :
    |G.cappedRows l z m v j n - G.rowAt l z v j n| ≤ charge m (G.beta j) := by
  unfold cappedRows rowAt row echo pair moment
  simp only [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (a.estimate _)

def cappedBounds (z : ℕ → ℤ) (m : ℕ) (b : Tendsto G.beta atTop atTop)
    (a : ∀ᶠ j in atTop, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) : G.Bounds l z :=
  G.fromRows l z (G.cappedRows l z m) (charge m ∘ G.beta)
    (fun v => a.mono fun _ u => capped_error z u v) ((charge_small m).comp b)

theorem regular_test (d : G.Grows atTop) (h : G.At atTop z 1) (p : 0 < μ)
    (b : Tendsto G.beta atTop atTop)
    (a : ∀ᶠ j in atTop, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) :
    (cappedBounds z m b a).Pass μ ↔ G.GappedLimit l μ :=
  Bounds.exact_test _ d h p

end Grid

#print axioms Grid.curvature_cost
#print axioms Grid.capped_error
#print axioms Grid.regular_test

end YMCS.Torus.WilsonLoop.Time
