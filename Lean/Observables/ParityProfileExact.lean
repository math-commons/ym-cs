import ParityProfileComparison
/-!
# Feasibility and attainment of the optimal row certificate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)

variable (q : t.Readings) (c : t.Expansions)

def exactCandidate (b : ℕ) : A.Candidate t q b where
  K i := Flow.sample (t.system i) (t.chart q i) t.amplitude
  B i _ _ := Flow.cellPrice (t.tests i)
  R _ _ := 0
  pos i _ j k := (abs_nonneg _).trans (Flow.cell (q i) (j,k,j))
  dual i _ j k w := (Flow.cell (q i) (j,k,w)).trans (le_mul_of_one_le_right
    ((abs_nonneg _).trans (Flow.cell (q i) (j,k,j)))
    (Real.one_le_exp_iff.mpr (mul_nonneg (Slice.rate_pos _).le dist_nonneg)))
  row := by intro i _ j; simp

lemma exact_upper (b : ℕ) :
    (A.exactCandidate t q b).upper c = A.measuredBand t q c b := by
  simp only [Candidate.upper,Candidate.allowance,exactCandidate,mul_zero,sum_const_zero,
    add_zero,measuredBand,sampledMain]

theorem best (b : ℕ) :
    IsLeast (Set.range (fun m : A.Candidate t q b => m.upper c)) (A.measuredBand t q c b) := by
  refine ⟨⟨_,A.exact_upper t q c b⟩,?_⟩
  rintro _ ⟨m,rfl⟩
  exact m.valid c

#print axioms exact_upper
#print axioms best
end Aligned
end YMCS.Torus.ParityClover.Grid
end
