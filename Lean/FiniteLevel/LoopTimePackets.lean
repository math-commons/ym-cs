import LoopTimeReduction
/-!
# Compressed insertions retain all separated products, including coincident packets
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

open Transfer
variable [CompleteSpace E]

abbrev Schedule := List (ℝ≥0 × List ℕ)

def packet (p : List ℕ) (x : History) := p.foldr History.mark x

def schedule : Schedule → History
  | [] => empty
  | (t,p)::v => later t (packet p (schedule v))

def Separated (v : Schedule) : Prop := ∀ y ∈ v, 0 < y.1

namespace Model
variable (A : Model S E)

def block (p : List ℕ) : E →L[ℂ] E := (p.map A.M).prod

lemma block_unit (p : List ℕ) : ‖A.block p‖ ≤ 1 := by
  induction p with
  | nil => exact (A.block []).opNorm_le_bound zero_le_one (fun _ => by rw [one_mul]; exact le_rfl)
  | cons i p ih =>
    change ‖A.M i * A.block p‖ ≤ 1
    exact (norm_mul_le _ _).trans (mul_le_one₀ (A.short i) (norm_nonneg _) ih)

lemma block_action (p : List ℕ) (x : History) :
    A.block p (A.state x) = A.state (packet p x) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change A.M i (A.block p (A.state x)) = _
    rw [ih,A.insert]
    rfl

def compressed (p : List ℕ) := compress A.flow (A.block p)

lemma compressed_short (p : List ℕ) : ‖A.compressed p‖ ≤ 1 :=
  (compress_short _ _).trans (A.block_unit p)

lemma single_adjoint (i : ℕ) : IsSelfAdjoint (A.compressed [i]) := by
  apply compress_selfadjoint
  simpa only [block,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    using A.adjoint i

def physical : Schedule → Transfer.support A.flow
  | [] => Transfer.project A.flow A.vacuum
  | (t,p)::v => (Transfer.reduced A.flow).T t (A.compressed p (physical v))

lemma schedule_cons (t : ℝ≥0) (p : List ℕ) (v : Schedule) :
    A.state (schedule ((t,p)::v)) = A.flow.T t (A.block p (A.state (schedule v))) := by
  rw [schedule,A.block_action,A.shift]

lemma physical_step (t : ℝ≥0) (p : List ℕ) (v : Schedule) :
    A.physical ((t,p)::v) = Transfer.project A.flow (A.flow.T t (A.block p (A.physical v))) :=
  commute_projection _ _ _

theorem physical_strict {v : Schedule} (h : Separated v) :
    (A.physical v:E) = A.state (schedule v) := by
  induction v with
  | nil => exact project_mem A.flow (invariant_mem _ A.fixed)
  | cons y v ih =>
    obtain ⟨t,p⟩ := y
    have e : 0 < t := h _ List.mem_cons_self
    have s : Separated v := fun _ u => h _ (List.mem_cons_of_mem _ u)
    rw [A.physical_step,ih s,A.schedule_cons,project_mem A.flow (in_support _ e _)]

lemma physical_coe (t : ℝ≥0) (p : List ℕ) {v : Schedule} (h : Separated v) :
    A.physical ((t,p)::v) = Transfer.project A.flow (A.state (schedule ((t,p)::v))) := by
  rw [A.physical_step,A.physical_strict h,A.schedule_cons]

theorem physical_correlation (t : ℝ≥0) (p : List ℕ) {v : Schedule} (h : Separated v) :
    ⟪Transfer.project A.flow A.vacuum,A.physical ((t,p)::v)⟫_ℂ = S (schedule ((t,p)::v)).word := by
  rw [A.physical_coe t p h,inner_project,project_mem A.flow (invariant_mem _ A.fixed),
    vacuum,A.basis.inner]
  rfl

end Model

#print axioms Model.block_unit
#print axioms Model.block_action
#print axioms Model.compressed_short
#print axioms Model.single_adjoint
#print axioms Model.schedule_cons
#print axioms Model.physical_step
#print axioms Model.physical_strict
#print axioms Model.physical_coe
#print axioms Model.physical_correlation

end YMCS.Torus.WilsonLoop.Time
