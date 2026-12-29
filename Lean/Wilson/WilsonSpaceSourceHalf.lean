import WilsonSpaceSourceRegular
/-!
# Exact finite pairing of a point anchor and a smooth spatial test
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}


def halfTest (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (p q : ℕ) (f : Window) (i : ℕ) (t : ℤ) (v : Plane.Base (N i)) :=
  ∑ y, conj (sample (N i) f y) * plate N b k L p q i t v y

theorem point_plate (p q n : ℕ) (i : ℕ) (t : ℤ) :
    ink N b k (sidesWithPoint L) (weightsWithPoint N) (2*p) (2*Nat.pair q n+1) i t - 1 =
      halfTest N b k L p q (windows n) i t 0 := by
  rw [ink,add_sub_cancel_left,stencil,weights_point,weights_smooth,sum_eq_single_of_mem 0
    (mem_univ _)]
  · simp only [halfTest,pointWeight,if_pos,one_mul,catalog,plate,sides_point,sides_smooth,
      expand,Nat.unpair_pair]
  intro x _ d
  simp [pointWeight,d]

theorem half_move (p q : ℕ) (f : Window) (i : ℕ) (t : ℤ) (v : Plane.Base (N i)) :
    halfTest N b k L p q f i t v =
      halfTest N b k L p q (shifted (chart _ v) f) i t 0 := by
  unfold halfTest
  symm
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ ?_
  intro y
  have l (x : Plane.Base (N i)) : (Equiv.addRight v) x = x + v := rfl
  rw [sampled_shift,l,plate,plate]
  rw [show across (b i) k (atPlace v (L i p)) (atPlace (y+v) (L i q)) t =
    across (b i) k (atPlace 0 (L i p)) (atPlace y (L i q)) t by
    simpa only [zero_add] using move_across (β:=b i) (k:=k) (a:=L i p) (a':=L i q) v 0 y t]

theorem tested_expand (p q : ℕ) (f g : Window) (i : ℕ) (t : ℤ) :
    tested N b k L p q f g i t - 1 =
      ∑ v, sample (N i) f v * halfTest N b k L p q g i t v := by
  rw [tested,add_sub_cancel_left]
  simp only [stencil,halfTest,mul_sum,mul_assoc]

#print axioms point_plate
#print axioms half_move
#print axioms tested_expand
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
