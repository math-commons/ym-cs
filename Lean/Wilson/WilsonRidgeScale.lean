import WilsonRidgeStep
/-!
# Normalized oscillation over a controlled interior time slab
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {S : ℕ} {v : ℤ → ℝ} {θ : ℝ}


variable {δ : ℝ} {x d : ℤ}

lemma Cool.displace (p : Cool S θ v) (t : 0 < δ)
    (lo : inter S δ x) (hi : inter S δ (x+n*d)) :
    n * (v (x+d) - v x) ≤ modulus θ δ := by
  obtain ⟨a,u⟩ := lo.bounds p.period t
  obtain ⟨b,w⟩ := hi.bounds p.period t
  have h := p.segment (x:=x) (d:=d) n
    (fun k e => step_between n k e ⟨a.le,u⟩ ⟨b.le,w⟩)
  linarith only [h,p.bounded t hi,p.floor x a.le u]

theorem Cool.displace_abs (p : Cool S θ v) (t : 0 < δ) (pn : 0 < n)
    (lo : inter S δ x) (hi : inter S δ (x+n*d)) (neg : inter S δ (x+n*(-d))) :
    |v (x+d) - v x| ≤ modulus θ δ / n := by
  have h := lo.bounds p.period t
  have k := hi.bounds p.period t
  have q := neg.bounds p.period t
  have a := step_between n 1 pn (x:=x) (d:=d) ⟨h.1.le,h.2⟩ ⟨k.1.le,k.2⟩
  have b := step_between n 1 pn (x:=x) (d:=-d) ⟨h.1.le,h.2⟩ ⟨q.1.le,q.2⟩
  simp only [Nat.cast_one,one_mul] at a b
  have m := p.convex (x+ -d) d b.1 b.2 (by omega) (by omega)
  rw [show x+ -d+d=x by omega] at m
  rw [le_div_iff₀' (by positivity),← abs_of_nonneg
    (show 0 ≤ (n:ℝ) by positivity),← abs_mul,abs_le]
  refine ⟨?_,p.displace t lo hi⟩
  have r := p.displace t lo neg
  linarith only [r,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

#print axioms Cool.displace
#print axioms Cool.displace_abs
end YMCS.Torus.WilsonLoop.Profile
