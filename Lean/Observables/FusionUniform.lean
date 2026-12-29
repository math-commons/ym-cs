import FusionDecay

/-!
# Plane comparison with a single reflected norm, uniformly in the insertions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

open Five.Exterior.LimitRank
open BoxControl (small)
variable {μ z : ℝ} {E : ℕ → ℝ}

lemma Control.cascade (u : Control l K E n) (h : Valid P) (q : Room P n)
    (p : 0 ≤ H) (v : Full l P n n n H) (k : ℕ) :
    dist (view l P (2^k*n) (2^k*n) (2^k*n)) (view l P n n n) ≤ 2*(H*E n) := by
  induction k generalizing n H with
  | zero =>
    have := (u.stage n le_rfl).1
    simp only [pow_zero,one_mul,dist_self]
    positivity
  | succ k ih =>
    obtain ⟨_,w,z⟩ := u.stage n le_rfl
    have j : 0 ≤ K := zero_le_one.trans u.rate
    obtain ⟨a,b⟩ := z h q p v
    have c := ih u.next (q.mono (by omega)) (mul_nonneg j p) a
    rw [pow_succ,mul_assoc]
    refine (dist_triangle _ (view l P (2*n) (2*n) (2*n)) _).trans ((add_le_add c b).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left w p]

theorem Control.plane (u : Control l K E n) (s : Scalar l r) (h : Valid P) (q : Room P n)
    (p : 0 ≤ H) (v : Full l P n n n H) :
    dist (InfiniteBox.plane l P) (view l P n n n) ≤ 2*(H*E n) := by
  obtain ⟨_,_,g⟩ := infinite_words s
  have y : Tendsto (fun k : ℕ => 2^k*n) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right _ u.pos)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  exact le_of_tendsto (((g _ h).1.comp y).dist tendsto_const_nhds)
    (Eventually.of_forall fun k => u.cascade h q p v k)

lemma Control.scale (u : Control l K E n) (h : Valid P) (q : Room P n)
    (p : 0 ≤ H) (v : Full l P n n n H) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ Full l P (2^k*n) (2^k*n) (2^k*n) C ∧
      C*E (2^k*n) ≤ H*E n*(1/2:ℝ)^k := by
  induction k generalizing n H with
  | zero => exact ⟨H,p,by simpa,by simp⟩
  | succ k ih =>
    obtain ⟨_,w,z⟩ := u.stage n le_rfl
    have j : 0 ≤ K := zero_le_one.trans u.rate
    obtain ⟨a,_⟩ := z h q p v
    obtain ⟨D,e,y,b⟩ := ih u.next (q.mono (by omega)) (mul_nonneg j p) a
    rw [pow_succ,mul_assoc]
    refine ⟨D,e,y,b.trans ?_⟩
    rw [pow_succ]
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w p)
      (by positivity : 0 ≤ (1/2:ℝ)^k) using 1 <;> ring

theorem Control.uniform (u : Control l K E n) (s : Scalar l r) (h : Valid P) (q : Room P n)
    (p : 0 ≤ H) (v : Full l P n n n H) (k : ℕ) :
    dist (InfiniteBox.plane l P) (view l P (2^k*n) (2^k*n) (2^k*n)) ≤
      2 * (H*E n*(1/2:ℝ)^k) := by
  have i : n ≤ 2^k*n := Nat.le_mul_of_pos_left n (by positivity)
  have z : Control l K E (2^k*n) :=
    ⟨u.pos.trans_le i,u.rate,fun _ j => u.stage _ (i.trans j)⟩
  obtain ⟨_,b,w,e⟩ := u.scale h q p v k
  exact (z.plane s h (q.mono i) b w).trans (mul_le_mul_of_nonneg_left e zero_le_two)

#print axioms Control.cascade
#print axioms Control.plane
#print axioms Control.scale
#print axioms Control.uniform

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
