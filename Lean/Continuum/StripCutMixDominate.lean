import StripCutMixDetect
/-! Bound each complex combination of a positive table by finitely many diagonal entries. The estimate applies to the matrix with its zero-energy contribution removed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Table} {E : ℝ → Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

def weighted (V : Table) (z : ℕ → ℂ) : Table := fun i j => conj (z i) * z j * V i j

lemma positive.weighted (p : positive V) (z : ℕ → ℂ) : positive (Mixed.weighted V z) := by
  intro D w
  have h : form D w (Mixed.weighted V z) = form D (fun i => w i * z i) V := by
    unfold form Mixed.weighted
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  rw [h]
  exact p D _

lemma positive.pair (p : positive V) (i j : ℕ) :
    2*(V i j).re ≤ (V i i).re + (V j j).re := by
  have a := (p {i,j} (plus i j (-1))).1
  have q : conj (V j i) = V i j := p.hermitian.apply i j
  have e := congrArg Complex.re q
  simp only [Complex.conj_re] at e
  rw [form_plus,map_neg,map_one] at a
  simp at a
  linarith

theorem positive.dominate (p : positive V) (D : Finset ℕ) (z : ℕ → ℂ) :
    (form D z V).re ≤ (D.card:ℝ) * ∑ i ∈ D, ‖z i‖^2 * (V i i).re := by
  have h := p.weighted z
  have d (i : ℕ) : (Mixed.weighted V z i i).re = ‖z i‖^2 * (V i i).re := by
    rw [Mixed.weighted,Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul]
  have l : (∑ i ∈ D, ∑ j ∈ D, 2*(Mixed.weighted V z i j).re) ≤
      ∑ i ∈ D, ∑ j ∈ D, ((Mixed.weighted V z i i).re + (Mixed.weighted V z j j).re) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => h.pair i j
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum,d] at l
  have u : (form D z V).re = ∑ i ∈ D, ∑ j ∈ D, (Mixed.weighted V z i j).re := by
    simp only [form,Mixed.weighted,Complex.re_sum]
  rw [u]
  linarith

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
