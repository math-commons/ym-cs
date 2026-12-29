import FusionSeed

/-!
# Uniform control of all octet-normalized words at each doubling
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

def EdgeBound (l : ℕ) (n : ℕ) (J ε : ℝ) :=
  ∀ a b, band n a → band n b →
    ∀ {m : ℕ} {P : Plan m} {H : ℝ}, Valid P → Room P n → 0 ≤ H → Full l P a b n H →
    Full l P a b (2*n) (J*H) ∧ dist (view l P a b (2*n)) (view l P a b n) ≤ H*ε

def Doubles (l : ℕ) (n : ℕ) (K ε : ℝ) :=
  ∀ {m : ℕ} {P : Plan m} {H : ℝ}, Valid P → Room P n → 0 ≤ H → Full l P n n n H →
    Full l P (2*n) (2*n) (2*n) (K*H) ∧
      dist (view l P (2*n) (2*n) (2*n)) (view l P n n n) ≤ H*ε

lemma EdgeBound.three (e : EdgeBound l n J ε) (j : 1 ≤ J) :
    Doubles l n (J^3) ((1+J+J^2)*ε) := by
  intro m P H h q p v
  have i : band n n := ⟨le_rfl,by omega⟩
  have u : band n (2*n) := ⟨by omega,by omega⟩
  have j : 0 ≤ J := zero_le_one.trans j
  have t : Room P (2*n) := q.mono (by omega)
  obtain ⟨b,w⟩ := e n n i i h.spin_valid q.spin_room p v.cycle
  obtain ⟨c,k⟩ := e n (2*n) i u h.spin_valid.spin_valid q.spin_room.spin_room
    (by positivity) b.cycle
  have r := c.cycle
  rw [spin_three] at r
  obtain ⟨a,y⟩ := e (2*n) (2*n) u u h q (by positivity) r
  rw [view_cycle l h t q q,view_cycle l h q q q] at w
  rw [view_cycle l h.spin_valid t.spin_room q.spin_room t.spin_room,
    view_cycle l h.spin_valid q.spin_room q.spin_room t.spin_room,
    view_cycle l h t t q, view_cycle l h t q q] at k
  rw [show J^3*H = J*(J*(J*H)) by ring]
  exact ⟨a,(dist_triangle _ (view l P (2*n) (2*n) n) _).trans
    ((add_le_add y ((dist_triangle _ (view l P (2*n) n n) _).trans
      (add_le_add k w))).trans_eq (by ring))⟩

theorem eventual_edge (f : Replicas.Profile l Z₀) (o : 0 < d) (v : 0 < μ)
    (a : Fast (Stress.rect Z₀) z d (pref d) μ) (j : 1 ≤ J) (p : Affordable l J) :
    ∀ᶠ n in atTop, EdgeBound l n J (√(16*small d μ n)) := by
  filter_upwards [p,BoxControl.cheap a v o,eventually_gt_atTop 0] with n u y i
  intro x b A B m P H h q z g
  have r : n < 2*n := by omega
  have w : |priceAt Z₀ x b n (2*n)| ≤ 16*small d μ n :=
    y _ _ _ _ A B ⟨le_rfl,by omega⟩ ⟨by omega,by omega⟩ r.le
  have k := g.comparison f h (q.mono A.1) (q.mono B.1) q r.le z
  unfold BoxControl.band at A B
  have d := u x b (2*n) A.1 (by omega) B.1 (by omega) le_rfl (by omega)
  refine ⟨g.grow q r (d.mono fun _ t => t.trans (pow_le_pow_right₀ j (by decide))),?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt ((abs_nonneg _).trans w)]
  exact k.trans (mul_le_mul_of_nonneg_left w (sq_nonneg H))

#print axioms EdgeBound.three
#print axioms eventual_edge

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
