import BeamDrift
/-!
# Necessary and sufficient tests for an active gapped charged limit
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

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {C : ∀ i, Channel (n i)}
variable {r K : ℝ} {μ : FiniteMeasure Band}

def Gapped (μ : FiniteMeasure Band) : Prop :=
  0 < (μ:Measure Band) active ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Cut μ r

def Observed (C : ∀ i, Channel (n i)) (d : ℕ → ℕ) : Prop :=
  (∃ ε : ℝ, 0 < ε ∧ Early C d ε) ∧ ∃ (s : ℝ) (m : ℕ → ℕ), 0 < s ∧ s < 1 ∧ Four C d m s

theorem OnGrid.criterion (g : OnGrid C d μ) (e : Enough n d) :
    Gapped μ ↔ Observed C d := by
  constructor
  · rintro ⟨p,r,u,v,h⟩
    obtain ⟨s,b,l⟩ := exists_between v
    obtain ⟨m,y⟩ := g.recover e p h b
    exact ⟨g.early_iff.mp p,s,m,u.trans b,l,y⟩
  rintro ⟨p,s,m,u,v,y⟩
  exact ⟨g.early_iff.mpr p,s,u,v,(y.late u).cut g u v⟩

lemma enough (p : ∀ i, 0 < a i) (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (w : Tendsto (fun i => a i*n i) atTop atTop) : Enough n d := by
  intro j
  filter_upwards [u.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2)),
    w.eventually (eventually_ge_atTop ((j:ℝ)*2))] with i b l
  have h : a i * (↑(j*d i):ℝ) ≤ a i * n i := by
    rw [Nat.cast_mul,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (show a i * ↑(d i) ≤ 2 from b)
      (Nat.cast_nonneg _)).trans l
  exact Nat.cast_le.mp (le_of_mul_le_mul_left h (p i))

variable {B : ∀ i, Cube (n i)} {φ : ℕ → ℕ} {ν : Label → FiniteMeasure Band}

theorem Joint.criterion (z : Joint B a φ ν) (p : ∀ i, 0 < a i)
    (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (w : Tendsto (fun i => a i*n i) atTop atTop) (y : Label) :
    Gapped (ν y) ↔ Observed (n:=n ∘ φ) (fun i => (B (φ i)).pick y) (d ∘ φ) := by
  have e := enough p u w
  refine OnGrid.criterion (fun j b => ?_)
    (fun j => z.increasing.tendsto_atTop.eventually (e j))
  have v := u.mul_const (j:ℝ)
  rw [one_mul] at v
  refine z.at_date y j (by positivity) (fun i => slot _ (j*d (φ i))) ?_
  refine (v.comp z.increasing.tendsto_atTop).congr' ?_
  filter_upwards [z.increasing.tendsto_atTop.eventually (e j)] with i l
  simp only [Function.comp_apply,slot,Fin.val_mk,min_eq_right l,Nat.cast_mul]
  ring

#print axioms OnGrid.criterion
#print axioms enough
#print axioms Joint.criterion

end Beam
end YMCS.Torus.WilsonLoop.Time
