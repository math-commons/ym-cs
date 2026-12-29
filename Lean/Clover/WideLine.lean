import CornerHeight
import WilsonBoxes
/-!
# Positive moments between resampled points
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox Torus.ShortTrace
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


lemma maximum (h : Padded Z w) (p : 0 < a) (g : a ≤ t) (l : t ≤ b)
    (u : Z a ≤ C) (v : Z b ≤ C) : Z t ≤ C := by
  have mid : ConvexMesh.Mid (fun i => Z (i+a)) := by
    intro i j k d
    exact hasSum_le (fun e => Corner.term_mid (h.1 e)
      (by omega : j+a+(j+a)=i+a+(k+a))) ((h.2.2 _ (by omega)).mul_left 2)
        ((h.2.2 _ (by omega)).add (h.2.2 _ (by omega)))
  have z := mid.ceiling (b:=b-a) (i:=t-a) (E:=C) (by simpa using u)
    (by rwa [Nat.sub_add_cancel (g.trans l)]) (by omega)
  rwa [Nat.sub_add_cancel g] at z

lemma lower (h : Padded Z w) (v : 0 < a) (z : 0 < c) (d : b+b = a+c) :
    2*Z b ≤ Z a + Z c := by
  have g : 0 < b := by omega
  exact hasSum_le (fun e => Corner.term_mid (h.1 e) d)
    ((h.2.2 b g).mul_left 2) ((h.2.2 a v).add (h.2.2 c z))

lemma fill (h : Padded Z w) (a₀ : m < a)
    (f : a ≤ x) (g : x ≤ a+m)
    (s : Z (a-m) ≤ C + ε) (t : |Z a-C| ≤ ε) (z : Z (a+m) ≤ C+ε) :
    |Z x-C| ≤ 3*ε := by
  have u := abs_le.mp t
  have w : Z a ≤ C + ε := by linarith
  have p := maximum h (by omega) f g w z
  have q := maximum h (by omega : 0 < a-m) (by omega : a-m ≤ a+a-x)
    (by omega : a+a-x ≤ a) s w
  have c := lower h (by omega : 0 < a+a-x) (by omega : 0 < x)
    (by omega : a+a = a+a-x+x)
  rw [abs_le]
  constructor <;> linarith

#print axioms maximum
#print axioms fill

end YMCS.Marked.FiniteLevel.WindowTest
