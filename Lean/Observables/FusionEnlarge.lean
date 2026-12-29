import FusionUniform

/-!
# One input cube suffices for uniform plane comparison at every finite rank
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

lemma fixed_toll (f : Replicas.Profile l Z₀) (i : 0 < a) (j : 0 < b)
    (o : 0 < n) (v : n < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ w in BoxControl.fine, toll l a b n d w ≤ C^8 := by
  let J := max 1 (bill Z₀ a b n d + 1)
  have h : 1 ≤ J := le_max_left _ _
  have z : bill Z₀ a b n d < J :=
    (lt_add_one _).trans_le (le_max_right _ _)
  have e : J ≤ J^8 := by simpa using pow_le_pow_right₀ h (by decide : 1 ≤ 8)
  exact ⟨J,h,((toll_limit f i j o v).eventually (gt_mem_nhds z)).mono fun _ t => t.le.trans e⟩

theorem fixed_jump (f : Replicas.Profile l Z₀) (o : 0 < n) (v : n < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} {P : Plan m} {H : ℝ},
      Room P n → Full l P n n n H → Full l P d d d (C*H) := by
  have i := o.trans v
  obtain ⟨A,p,a⟩ := fixed_toll f o o o v
  obtain ⟨B,q,b⟩ := fixed_toll f o i o v
  obtain ⟨C,r,c⟩ := fixed_toll f i i o v
  refine ⟨C*B*A,by positivity,?_⟩
  intro m P H h y
  have t := (y.cycle.grow h.spin_room v a).cycle
  have z := (t.grow h.spin_room.spin_room v b).cycle
  rw [spin_three] at z
  simpa only [mul_assoc] using z.grow h v c

def Approximates (l n : ℕ) (C : ℝ) (L : ℕ → ℕ) :=
  ∀ {m : ℕ} {P : Plan m} {H : ℝ}, Valid P → Room P n → 0 ≤ H → Full l P n n n H →
    ∀ k, dist (InfiniteBox.plane l P) (view l P (L k) (L k) (L k)) ≤ C*(1/2:ℝ)^k*H

theorem uniform (s : Scalar l r) (o : 0 < n) :
    ∃ (C : ℝ) (L : ℕ → ℕ), (∀ k, n ≤ L k) ∧ Tendsto L atTop atTop ∧ Approximates l n C L := by
  obtain ⟨K,E,h⟩ := controls s
  obtain ⟨d,v,u⟩ := ((eventually_gt_atTop n).and h).exists
  have scalar := s
  obtain ⟨_,_,_,_,f,_⟩ := s
  obtain ⟨B,p,b⟩ := fixed_jump f o v
  have t : Tendsto (fun k : ℕ => 2^k*d) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right _ u.pos)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  refine ⟨2*(B*E d),_,fun k => v.le.trans (Nat.le_mul_of_pos_left d (by positivity)),t,?_⟩
  intro m P H g q j w k
  refine (u.uniform scalar g (q.mono v.le) (mul_nonneg p j) (b q w) k).trans_eq ?_
  ring

#print axioms fixed_toll
#print axioms fixed_jump
#print axioms uniform

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
