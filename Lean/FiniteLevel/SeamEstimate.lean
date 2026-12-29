import SeamEdges
/-!
# A finite signed susceptibility estimate with only four exceptional pairs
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
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}

def edgeCost (c : ℝ) := 24 * exp c + 720 * exp c ^ 2

lemma guards (cut : SiteCut.Cut N) (t : Date cut)
    (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (v : Budget β k c Y) :
    ‖probe β k Y (pair cut β k t)‖ ≤ edgeCost c ∧
      -edgeCost c ≤ form cut β k (pair cut β k t) := by
  have s := all_edges cut t (by linarith : 0 < β) v (rate_bound d p b w)
  have h := (abs_le.mp (edge_form cut t d p b w)).1
  unfold edgeCost
  exact ⟨s.trans (le_add_of_nonneg_right (by positivity)),
    le_trans (neg_le_neg (le_add_of_nonneg_left (by positivity))) h⟩

theorem estimate (u : Halving.ready N β) (p : Prices 1 D) (y : OnWall cut Y)
    (v : Budget β k (Mirror.fee k D) Y) (z : 0 ≤ r) :
    4*r*‖probe β k Y (total N β k)‖ ≤
      4*r^2 * variance N β k + 1 + 4 * price r (edgeCost (Mirror.fee k D)) / (N cut.axis).val := by
  have a := u.2.1
  have g := allowance (S:=edges cut) (P:=pair cut β k) k (by linarith : 0 ≤ β) y z
    (fun _ h => paired β k h)
    (fun t _ => guards cut t u.1 p a (Mirror.fund p k u.2.2) v)
  have b : 0 < ((N cut.axis).val:ℝ) := by positivity
  rw [all_pairs,norm_smul,abs_of_pos (by positivity),identity,ZMod.card] at g
  have h : ((edges cut).card:ℝ) ≤ 4 := by exact_mod_cast edge_count cut
  have c := g.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h
    (by unfold price edgeCost; positivity)))
  apply (mul_le_mul_iff_left₀ b).mp
  rw [add_mul,div_mul_cancel₀ _ b.ne']
  linarith only [c]

variable {i : Axis}
def spatial (F : Layer N i) : Probe N := ⟨F.fn,F.cont⟩

lemma spatial_budget (F : Layer N i) (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) : Budget β k c (spatial F) := by
  have t : spatial F = witness [F] := by ext U; simp [spatial,witness]
  rw [t]
  exact prepared d p b w _

theorem spatial_bound (u : Halving.ready N β) (p : Prices 1 D) (k : ℤ)
    (z : 0 ≤ r) (F : Layer N i) :
    4*r*‖probe β k (spatial F) (total N β k)‖ ≤
      4*r^2 * variance N β k + 1 + 4 * price r (edgeCost (Mirror.fee k D)) / (N i).val := by
  obtain ⟨n,e⟩ := u.1 i
  let cut : SiteCut.Cut N := ⟨i,F.atSite i,n,e⟩
  have y : OnWall cut (spatial F) := by
    refine ⟨F.bound,fun B U V => cut.onWall F B U V ?_⟩
    simp [SiteCut.Cut.wall,SiteCut.Cut.height,SiteCut.Cut.coord,cut]
  exact estimate u p y (spatial_budget F u.1 p u.2.1 (Mirror.fund p k u.2.2)) z

#print axioms guards
#print axioms estimate
#print axioms spatial_budget
#print axioms spatial_bound

end Seam

end YMCS.Marked.FiniteLevel.Flow
