import JetProjection
/-!
# Passing the parity estimates back to a prescribed chart
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Marked.Rows TagMoment Torus Torus.Vacuum Response
variable {ι α : Type} [Fintype ι] {n : ℕ} {P : Parameters}
    (V : Input ι α Colour.Triple ℂ) (tag : α → Option (Fin n)) (v : α → ℂ)
    (s : Spare P)

namespace Leading

def singleton (b : Leading ι 1 s) := oddMean b.W P s b.t b.u b.w

def connected (b : Leading ι 2 s) := oddPair b.W P s b.t b.u b.w

variable {η r : ℝ}

theorem inherited (tag : α → Option (Fin 1)) (b : Leading ι 1 s)
    (e : SameJets V tag v s b) (h : b.weak s η) :
    |(base V P tag v s 0 + meanResponse V P tag v s 0).im - b.singleton s| ≤
      η * loadFactor P.t P.δ 4 := by
  letI := b.count
  letI := b.order
  rw [e.mean_eq,base,e.quad_eq]
  exact mean_odd_error b.W P s b.row b.j b.t b.hit h b.quiet b.real

theorem direct (tag : α → Option (Fin 2)) (b : Leading ι 2 s)
    (e : SameJets V tag v s b) (h : b.Separated s η r) :
    |(covariance (gaussian ι P) (quadField V P tag v s 0) (quadField V P tag v s 1) +
      pairResponse V P tag v s 0 1).im - b.connected s| ≤
      Real.exp (-r) * pairLoad P.t P.δ η := by
  letI := b.count
  letI := b.order
  obtain ⟨X,d,p,L,D,ρ,hr,nn,inc,diam,c,cost⟩ := h
  rw [e.pair_eq,e.quad_eq,e.quad_eq]
  have a : 0 ≤ pairLoad P.t P.δ η := by
    have hη := c.nn
    have t := P.tp
    have u := t.trans_le P.td
    have i := coefficient_pos 4
    have j := coefficient_pos 6
    unfold pairLoad loadFactor
    positivity
  exact (pair_odd_error b.W P s b.row b.j b.t b.hit nn inc diam c hr b.quiet b.real).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg cost)) a)

#print axioms inherited
#print axioms direct
end Leading
end YMCS.Curvature.Jet
end
