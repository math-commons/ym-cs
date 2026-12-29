import BeamDuo
/-!
# One early drop and one late comparison suffice for the two spins together
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {B : ∀ i, Cube (n i)}
variable {r s : ℝ} {ν : Label → FiniteMeasure Band} {φ : ℕ → ℕ}

def First (B : ∀ i, Cube (n i)) (d : ℕ → ℕ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop,
    ε ≤ (B i).reading (d i) - (B i).reading (2*d i)

theorem PairGrid.first (g : PairGrid B d ν) : Lit ν ↔ First B d := by
  let f := fun p : Bool => heat (ν (p,false)) 1 - heat (ν (p,false)) 2
  have e (p : Bool) : 0 < f p ↔ 0 < (ν (p,false) : Measure Band) active := by
    unfold f
    rw [sub_pos]
    exact activity _ (by norm_num) (by norm_num)
  have b (p : Bool) : 0 ≤ f p := sub_nonneg.mpr (decreasing _ (by norm_num) (by norm_num))
  have v (p : Bool) := (g p 1 (by decide)).sub (g p 2 (by decide))
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] at v
  have h : Tendsto (fun i => (B i).reading (d i) - (B i).reading (2*d i)) atTop
      (𝓝 (2*f true + 3*f false)) := by
    refine (((v true).const_mul 2).add ((v false).const_mul 3)).congr (fun i => ?_)
    unfold Cube.reading
    ring
  constructor
  · rintro ⟨p,u⟩
    have a : 0 < 2*f true + 3*f false := by
      cases p <;> linarith [(e _).mpr u,b true,b false]
    obtain ⟨ε,l,y⟩ := exists_between a
    exact ⟨ε,l,h.eventually (le_mem_nhds y)⟩
  rintro ⟨ε,l,y⟩
  have u := l.trans_le (ge_of_tendsto h y)
  rcases lt_or_ge 0 (f true) with k|k
  · exact ⟨true,(e true).mp k⟩
  exact ⟨false,(e false).mp (by linarith)⟩

theorem PairGrid.recover (g : PairGrid B d ν) (e : Enough n d) (p : Lit ν)
    (h : ∀ y : Bool, Cut (ν (y,false)) r) (q : r < s) :
    ∃ m, Window B d m s := by
  let P := fun i j => (j+1+3)*d i ≤ n i ∧
    bend (B i).reading (d i) (j+1+1) ≤ s*bend (B i).reading (d i) (j+1)
  have a (j : ℕ) : ∀ᶠ i in atTop, P i j := by
    have u : second ν (j+1) < s * second ν j := by
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right q (p.positive j))
      unfold second
      linarith [(h true).ratio j,(h false).ratio j]
    obtain ⟨z,lo,hi⟩ := exists_between u
    have v := (g.limit (j+1)).eventually (ge_mem_nhds lo)
    have k := ((g.limit j).const_mul s).eventually (le_mem_nhds hi)
    filter_upwards [e (j+1+3),v,k] with i b l r
    exact ⟨b,le_trans l r⟩
  obtain ⟨w,u,y⟩ := drift a
  exact ⟨fun i => w i+1,tendsto_atTop_mono (fun i => Nat.le_succ (w i)) u,
    y.mono (fun _ k => k.1),y.mono (fun _ k => k.2)⟩

#print axioms PairGrid.first
#print axioms PairGrid.recover

end Beam
end YMCS.Torus.WilsonLoop.Time
