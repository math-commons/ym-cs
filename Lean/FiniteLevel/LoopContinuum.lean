import LoopClover
import EvenLimits
/-!
# A fixed-torus theorem for centered combinations of shrinking loops
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open YMCS.Marked.FiniteLevel.FiveBox.SiteCut

variable {n m : ℕ} {R : ℝ} {X : Samples n} {O : ℕ → Observation R n}

def localSource (β : ℝ) (p : Label) (x : Site N) (U : Field N) :=
  (β : ℂ)/32 * combination x p U

def subtract (β : ℝ) (k : ℤ) (h : ℕ+) (m : ℕ) (p : Label) :=
  regular β k (MomentCap.radiusAt m β)
    (localSource β p (0 : Site (cube h)))

def localProduct (a β : ℝ) (k : ℤ) (h : ℕ+) (m : ℕ) (p : Fin n → Label)
    (x : Fin n → Site N) (U : Field N) :=
  ∏ j, ((localSource β (p j) (x j) U - subtract β k h m (p j)) / (a : ℂ)^3)

def localMoment (k : ℤ) (m : ℕ) (p : Fin n → Label) (o : Observation R n) :=
  let β := beta 1 o.grid.a
  regular β k (MomentCap.radiusAt m β)
    (localProduct o.grid.a β k o.grid.ref m p o.node)

lemma source_eq (β : ℝ) (p : Label) (x : Site N) :
    localSource β p x = fun U => Y β U x p := funext fun U => (clover_eq β x p U).symm

lemma moment_eq (k : ℤ) (m : ℕ) (p : Fin n → Label) (o : Observation R n) :
    localMoment k m p o = MomentCap.measured k m p o := by
  simp only [localMoment,MomentCap.measured,MomentCap.reading]
  congr 1
  funext U
  simp only [localProduct,subtract,source_eq,
    MomentCap.raw,MomentCap.centered,MomentCap.refCenter]

theorem shrinking (r : 0 < R) (k : ℤ) (v : n ≤ m) (p : Fin n → Label)
    (x : X ∈ separated n) (d : ∀ᶠ j in atTop, MomentCap.even (O j))
    (g : Tendsto (fieldNode ∘ O) atTop (𝓝 (0,X))) :
    Tendsto (localMoment k m p ∘ O) atTop (𝓝 (Continuum.correlation one_pos k r p X)) := by
  rw [show localMoment k m p (R:=R) = MomentCap.measured k m p from funext (moment_eq k m p)]
  exact MomentCap.continuum r k v p x d g

#print axioms source_eq
#print axioms moment_eq
#print axioms shrinking

end YMCS.Torus.WilsonLoop
