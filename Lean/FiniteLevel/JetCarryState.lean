import JetCarryConnected
import JetCarryBalance
import JetHistory
/-!
# Fields on an intermediate grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
def Rule.cap (r : Rule p) := 4*(r.D+16)
def Rule.mixedCap (r : Rule p) := 4*r.H

lemma Rule.cap_pos (r : Rule p) : 0 < r.cap := by
  have := r.size
  unfold cap
  positivity

lemma Rule.mixedCap_pos (r : Rule p) : 0 < r.mixedCap := by
  have := r.H_pos
  unfold mixedCap
  positivity

lemma pair_chart {φ : Fin 2 → Field M → ℂ} {q : Fin 2 → Site M}
    (price : ∀ i, Rated p (q i) (φ i) b) (hb : 0 < b) :
    ChartFields p q φ (fun _ => weight b) := by
  choose z X u v using fun i => (price i).normalize (weight_pos hb)
  refine ⟨X,z,?_,v⟩
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => u i) (exp_pos 8).le).trans_eq ?_
  rw [weight,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp

/-- Each one-point field retains its actual constant. Its global
bound at this point controls oscillation from the identity only. -/
structure State (r : Rule p) (X : Locations 2) (z : ℝ)
    (Y : Field M → ℝ) (β : ℝ) where
  φ : Fin 2 → Field M → ℂ
  ψ : Field M → ℂ
  regular : regularMarks φ
  valid : Bounded ψ ∧ GaugeFixed ψ
  zero : ψ 1 = 0
  marks : ∀ i, Runs p r.a Y β X i (φ i) (r.leaf z β)
  bond : Runs p r.a Y β X 0 ψ (r.bond z β)
  span : ∀ i, PricedField (r.cap * units z β) (center (φ i))
  total : PricedField (r.mixedCap * units z β) ψ

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}

namespace State
variable (d : State r X z Y β)

def observable (V : Field M) := d.ψ V + d.φ 0 V * d.φ 1 V
def sample (I : Laws M) : Cluster.Sample := ⟨M,I,d.observable⟩

lemma chart (hz : 0 < z) (h : r.threshold ≤ β) :
    ChartFields p (address M X) d.φ (fun _ => weight (r.leaf z β)) :=
  pair_chart (fun i => (d.marks i).here (r.threshold_floor.trans h)) (r.leaf_pos hz h)

lemma single (hz : 0 < z) (h : r.threshold ≤ β) :
    ChartFields p (fun _ : Fin 1 => address M X 0) (fun _ => d.ψ)
      (fun _ => weight (r.bond z β)) := by
  have t := r.bond_pos hz h
  refine chart_one (d.bond.here (r.threshold_floor.trans h)) (weight_pos t) ?_
  rw [weight,mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

#print axioms chart
#print axioms single
end State
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
