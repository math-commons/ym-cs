import SpanClause
import WideSignal
/-!
# The five readings at any fixed odd multiple of the base aspect
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

theorem often (k : 0 < m) (g : c+c=3*m+1)
    (h : ∃ᶠ j in atTop, Two (B.logs l j) r m c) :
    Often B l r := by
  exact (h.and_eventually (enough B r (by omega : 3 ≤ 3*m))).mono
    fun _ t => t.1.pass k g t.2

theorem plane (k : 0 < m) (g : c+c=3*m+1)
    (h : ∃ᶠ j in atTop, Two (B.logs l j) r m c) (a : 0 < r) :
    Constructed l := (often k g h).plane a

theorem clover {s : ℕ+} (t : YMCS.Level.Trial s l) (hs : 2 ≤ s.val) (o : 0 < l)
    (k : 0 < m) (g : c+c=3*m+1)
    (h : ∃ᶠ j in atTop, Two (B.logs l j) (2*l) m c) :
    Constructed l ∧ (t.sees → GapAt l (2*l)) :=
  ⟨plane k g h (by omega),YMCS.Level.PureGuard.trial_window o hs (often k g h) t⟩

#print axioms often
#print axioms plane
#print axioms clover

end YMCS.Marked.FiniteLevel.WindowTest
