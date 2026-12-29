import SignedFiveBatchRate
/-! Bring every physical clover back into the fine integrand of the uncut first step. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

def cloverTest (β : ℝ) (d : ℂ) (p : Label) (w : Site N) (U : Field N) :=
  (Y β U w p - d)/((2*β:ℝ):ℂ)

lemma clover_in_patch (w : Wide N) (p : Label) (x : Site N) (g : 0 < β) {c : ℂ}
    (e : ‖c‖ ≤ β) (l : ℕ+) : Box (spanFine l)
      (shiftedTo (anchor (reachFace l) x) (cloverTest β c p x)) := by
  have b : 3 ≤ reachFace l := by
    change 3 ≤ l.val + (14*l.val+2)
    have y : 1 ≤ l.val := l.property
    omega
  exact ((central (reachFace l) x).weaken b).shifted_mark w g p e

def physicalWord (q : Mesh 1) (d : Fin n → ℂ) (a : Fin n → Label) (x : Fin n → Site N)
    (U : Field N) := shifted (beta 1 q.a) a x d U / (q.a:ℂ)^(3*n)

lemma normalized_word (q : Mesh 1) (d : Fin n → ℂ) (a : Fin n → Label) (x : Fin n → Site N) :
    productAt (fun j => cloverTest (beta 1 q.a) (d j) (a j) (x j)) =
      fun U => shifted (beta 1 q.a) a x d U / ((2*beta 1 q.a:ℝ):ℂ)^n := by
  funext U
  simp only [productAt,cloverTest,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,shifted]

lemma scale_cost (q : Mesh 1) (n j : ℕ) :
    q.a^(j+4*n+1)*(2*beta 1 q.a)^n/q.a^(3*n) = 8^n*q.a^(j+1) := by
  have u := q.pos
  rw [beta,mul_one,show 2*(4/q.a) = 8/q.a by ring,div_pow,
    show j+4*n+1 = j+1+n+3*n by omega,pow_add _ (j+1+n),pow_add _ (j+1) n]
  field_simp

end YMCS.Marked.Shell.LocalPhase
end
