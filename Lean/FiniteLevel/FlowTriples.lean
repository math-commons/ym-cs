import FlowReading
/-!
# Clearing the three-copy normalization at each rational lattice reading
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

def exchange (k : ℤ) (n m j : ℕ) (β : ℝ) :=
  let X := unitBox n m j 1
  let Y := unitBox n m j 2
  inserted Y k β * plain X k β - inserted X k β * plain Y k β

def gridBeta (n m j i : ℕ) := base j * point (bins n m j) i

lemma gridBeta_pos (n m j i : ℕ) : 0 < gridBeta n m j i :=
  mul_pos (base_pos _) (by unfold point; positivity)

def valueAt (k : ℤ) (n m j i : ℕ) :=
  let b := gridBeta n m j i
  plain (unitBox n m j 2) k b * plain (unitBox n m j 1) k b

def edgeAt (k : ℤ) (n m j i : ℕ) :=
  2 * size n m j * base j * |exchange k n m j (gridBeta n m j i)|

def cubeAt (k : ℤ) (n m j i : ℕ) := divisor k n m j (gridBeta n m j i)

theorem cubeAt_pos (k : ℤ) (n m j i : ℕ) : 0 < cubeAt k n m j i :=
  pow_pos (plain_pos _ _ (gridBeta_pos _ _ _ _).le) _

lemma speed_eq (k : ℤ) (n m j : ℕ) (h : 0 < base j * x) :
    speed k n m j x =
      -(2 * size n m j * base j * exchange k n m j (base j*x) / divisor k n m j (base j*x)) := by
  have a := plain_pos (unitBox n m j 1) k h.le
  have b := plain_pos (unitBox n m j 2) k h.le
  rw [speed,pureValue,logRatio,ratio_eq _ _ _ _ h.le,grad_eq,delta,
    inserted_eq _ _ h.le,inserted_eq _ _ h.le]
  unfold exchange divisor
  dsimp only
  field_simp

theorem sample_eq (k : ℤ) (n m j i : ℕ) :
    sample k n m j i = edgeAt k n m j i / cubeAt k n m j i := by
  rw [sample,speed_eq _ _ _ _ (gridBeta_pos n m j i),abs_neg,abs_div,abs_mul,
    abs_of_pos (mul_pos (mul_pos two_pos (size_pos n m j)) (base_pos j)),
    abs_of_pos (show 0 < divisor k n m j (base j * point (bins n m j) i) from cubeAt_pos k n m j i)]
  rfl

theorem score_eq (k : ℤ) (r n m j i : ℕ) :
    score k r n m j i =
      (price r * valueAt k n m j i + edgeAt k n m j i / 8) / cubeAt k n m j i := by
  have e := gridBeta_pos n m j i
  have h := plain_pos (unitBox n m j 1) k e.le
  rw [score,pureValue,logRatio,← gridBeta,ratio_eq _ _ _ _ e.le,sample_eq]
  unfold valueAt cubeAt divisor
  dsimp only
  field_simp

#print axioms cubeAt_pos
#print axioms speed_eq
#print axioms sample_eq
#print axioms score_eq

end YMCS.Marked.FiniteLevel.Flow
