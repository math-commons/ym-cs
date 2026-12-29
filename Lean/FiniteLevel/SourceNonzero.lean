import SourceRadius
/-!
# Stability of signed partition values and normalized Wilson insertions
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

open Torus.WilsonLoop.Time
def reading (β : ℝ) (k : ℤ) (L : List (Layer N 2)) (S : Finset (Place N)) (z : ℂ) :=
  pairing β k L (total S z)

def ratio (β : ℝ) (k : ℤ) (S : Finset (Place N)) (z : ℂ) := reading β k [] S z

lemma origin (β : ℝ) (k : ℤ) (L : List (Layer N 2)) (S : Finset (Place N)) :
    reading β k L S 0 = expectation β k (Layer.eval L) := by
  rw [reading,pairing_apply]
  simp only [total_apply,zero_mul,Complex.exp_zero,mul_one]

lemma nonzero (N : Shape) (k : ℤ) (b : 0 ≤ β) : Z N β k ≠ 0 := by
  rw [(strict_trace N b k).1]
  exact Complex.ofReal_ne_zero.mpr (strict_trace N b k).2.ne'

lemma start (k : ℤ) (b : 0 ≤ β) (S : Finset (Place N)) : ratio β k S 0 = 1 := by
  rw [ratio,origin,expectation]
  simpa [Layer.eval,Z] using div_self (nonzero N k b)

theorem displacement (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (h : ‖z‖ ≤ radius β c S.card) (L : List (Layer N 2)) :
    ‖reading β k L S z - reading β k L S 0‖ ≤ 1/3 := by
  have v := disk_delta d b p w h L
  rw [mul_sub,map_sub,mul_one] at v
  rw [origin]
  exact v

theorem proximity (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (h : ‖z‖ ≤ radius β c S.card) :
    ‖ratio β k S z - 1‖ ≤ 1/3 := by
  rw [← start k (by linarith : 0 ≤ β) S]
  exact displacement d b p w h []

theorem separation (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (h : ‖z‖ ≤ radius β c S.card) :
    2/3 ≤ ‖ratio β k S z‖ := by
  have q := norm_sub_norm_le (1:ℂ) (ratio β k S z)
  rw [norm_one,norm_sub_rev] at q
  linarith only [q,proximity d b p w h]

theorem bounded (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (h : ‖z‖ ≤ radius β c S.card) (L : List (Layer N 2)) :
    ‖reading β k L S z‖ ≤ 4/3 := by
  have q := (norm_sub_norm_le _ _).trans (displacement d b p w h L)
  rw [origin] at q
  linarith only [q,Layer.expectation_bound d β k L]

theorem normalized (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (h : ‖z‖ ≤ radius β c S.card) (L : List (Layer N 2)) :
    ‖reading β k L S z / ratio β k S z‖ ≤ 2 := by
  have u := separation d b p w h
  rw [norm_div,div_le_iff₀ (lt_of_lt_of_le (by norm_num) u)]
  linarith only [u,bounded d b p w h L]

#print axioms start
#print axioms displacement
#print axioms proximity
#print axioms separation
#print axioms bounded
#print axioms normalized

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
