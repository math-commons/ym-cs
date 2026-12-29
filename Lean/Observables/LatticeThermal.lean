import LatticeInfinite

/-!
# At a verified lattice spacing every finite pattern has a thermodynamic limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}

def move (P : Pattern m) (b : Axis → ℕ) : Pattern m :=
  ⟨P.labels,fun j i => P.pts j i + b i⟩

lemma move_eq (w : Mesh 1) (l : ℕ) (P : Pattern m) (f : Axis → ℕ) (a b c : ℕ) :
    valueAt w l (move P f) a b c = valueAt w l P a b c := by
  rw [valueAt,valueAt,readAt,readAt,base_eq,base_eq]
  have u : embed (dim c a b) (move P f) =
      fun j => embed (dim c a b) P j + (fun i => (f i : ℕ) : Site (dim c a b)) := by
    funext j i
    exact Nat.cast_add _ _
  rw [u]
  exact (moment_shift _ _ _ _ _).symm

lemma move_infinite (w : Mesh 1) (l : ℕ) (P : Pattern m) (f : Axis → ℕ) :
    thermodynamic w l (move P f) = thermodynamic w l P := by
  unfold thermodynamic
  simp only [move_eq]

lemma ready_later (h : Ready β l (width r)) (i : ℕ) :
    Ready β l (width (height r i)) := by
  rw [width_height]
  refine ⟨h.1,h.2.1.trans (Nat.le_mul_of_pos_left _ (by positivity)),?_⟩
  intro x u y v
  apply (h.2.2.iterate h.1 h.2.1 i x u y v).trans
  unfold Five.Exterior.Slab.AlongTime.Lattice.allowance
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr
    (neg_le_neg (pow_le_pow_right₀ (by norm_num) (Nat.zero_le i)))) (by norm_num)

lemma room_later (P : Pattern m) (r : ℕ) :
    ∀ᶠ i in atTop, Placed (move P (fun _ => 2)) (height r i) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  filter_upwards [eventually_gt_atTop (P.pts j k+5)] with i u
  have b := Nat.lt_two_pow_self (n:=i)
  have e := Nat.le_mul_of_pos_right (2^i) (show 0 < r+1 by omega)
  change 2 ≤ P.pts j k+2 ∧ P.pts j k+2+2 < height r i
  unfold height
  omega

lemma start_later (h : Ready (beta 1 w.a) l (width r)) (P : Pattern m) :
    ∃ (s : ℕ) (H : ℝ), StartBox w l (move P (fun _ => 2)) s H := by
  obtain ⟨i,q⟩ := (room_later P r).exists
  let a := scale r i
  let U := move P (fun _ => 2)
  let f (T) := ‖readAt w l U a a a T‖
  have t : 0 ≤ ∑ T, f T := sum_nonneg fun _ _ => norm_nonneg _
  exact ⟨height r i,1+∑ T, f T,le_add_of_nonneg_right t,q,ready_later h i,fun T _ =>
    (single_le_sum (f:=f) (fun _ _ => norm_nonneg _) (mem_univ T)).trans
      (le_add_of_nonneg_left zero_le_one)⟩

theorem fixed_lattice (h : Ready (beta 1 w.a) l (width r)) (P : Pattern m)
    {a b c : ι → ℕ} (k : 1 ≤ K) (e : ∀ n, ∀ᶠ j in φ, Outer K n (a j) (b j) (c j)) :
    Tendsto (fun j => valueAt w l P (a j) (b j) (c j)) φ (𝓝 (thermodynamic w l P)) := by
  obtain ⟨_,_,y⟩ := start_later h P
  simpa only [move_eq,move_infinite] using y.limit k e

#print axioms move_eq
#print axioms move_infinite
#print axioms ready_later
#print axioms room_later
#print axioms start_later
#print axioms fixed_lattice

end YMCS.Marked.InfiniteBox.Discrete
