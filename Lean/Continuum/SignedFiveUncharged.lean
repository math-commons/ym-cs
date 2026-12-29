import SignedFivePlainSlab
/-! Apply a scalar only at the sites without a prescribed failure. -/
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
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {R E : Finset ι}

def lowerProbe (a : q.a ≤ 1) (j w : ℕ) (f : Probe) : Probe where
  f U := (q.a^(j+2))^w * f.f U
  meas := measurable_const.mul f.meas
  pos U := mul_nonneg (pow_nonneg (pow_nonneg q.pos.le _) _) (f.pos U)
  hi U := mul_le_one₀ (pow_le_one₀ (pow_nonneg q.pos.le _) (pow_le_one₀ q.pos.le a))
    (f.pos U) (f.hi U)

def temporary (a : q.a ≤ 1) (j w : ℕ) (S : Finset ι) (u : ι → Probe) :=
  fun i => if i ∈ S then u i else lowerProbe a j w (u i)

lemma temporary_block (a : q.a ≤ 1) (j w : ℕ) (S : Finset ι) (u : ι → Probe)
    (i : ι) (b : block (w-1) 2 (u i)) : block (w-1) 2 (temporary a j w S u i) := by
  unfold temporary
  split
  · exact b
  intro U V v
  simp only [lowerProbe,b U V v]

lemma plain_line (a : q.a ≤ 1) (j w : ℕ) (S A : Finset ι) (u : ι → Probe)
    (x : ι → Index) (d : Disjoint A S) (U : Input) :
    (line A x (temporary a j w S u)).f U ≤ (q.a^(j+2))^(w*A.card) := by
  rw [pow_mul,← prod_const]
  simp only [line]
  refine prod_le_prod (fun i _ => (carried (x i) (temporary a j w S u i)).pos U) ?_
  intro i e
  have h : i ∉ S := disjoint_left.mp d e
  simp only [temporary,if_neg h,carried,lowerProbe]
  exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg q.pos.le _) _) ((u i).hi _)

end YMCS.Marked.Shell.LocalPhase
end
