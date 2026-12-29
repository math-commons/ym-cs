import SignedFiveCenteredJet
import SignedFiveCurveScale
/-! Exact physical readings as functions of inverse coupling at fixed integer geometry. -/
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


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

def diagCurve (k : ℤ) (q : Mesh 1) (b : ℝ) :=
  microScale b * (baseMean b k (0 : Site q.sides) (diag 0) -
    baseMean b k (0 : Site (cube q.ref)) (diag 0))

def wordCurve (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) (b : ℝ) :=
  microScale b ^ n * polyWord k o.node p univ (fun _ => 1) b

lemma diag_read (k : ℤ) (q : Mesh 1) : oneDiag k 0 q = diagCurve k q (beta 1 q.a) := by
  have a (b) : center b k q.ref (diag 0) = target b k (diag 0) (0 : Site (cube q.ref)) := rfl
  rw [oneDiag,single,a,pull_target,pull_target,diagCurve,micro_eq]
  ring

lemma curve_read (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :
    localRead k p o = wordCurve k p o (beta 1 o.grid.a) := by
  simp only [localRead,prodMean,pull_local,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,wordCurve,polyWord,one_mul]
  exact expect_factor _ _ _ _

end YMCS.Marked.Shell.LocalPhase
end
