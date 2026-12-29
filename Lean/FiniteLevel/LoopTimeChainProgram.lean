import LoopTimeChainInclusions
/-!
# Time-ordered mixed products with arbitrary Wilson packets and exact coincidences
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Chains
open Corridor

abbrev Program (u : Ultrafilter Index) := List (Delay u × List ℕ)

def Exact (p : Program u) :=
  ∀ z ∈ p, z.1.date = 0 → ∀ᶠ i in (u : Filter Index), z.1.tick i = 0

def program (e : (u : Filter Index) ≤ tower) (p : Schedule) : Program u :=
  p.map fun z => (Delay.basic e z.1,z.2)

lemma exact_program (e : (u : Filter Index) ≤ tower) (p : Schedule) : Exact (program e p) := by
  intro x h
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  change y.1 = 0 → _
  intro k
  exact Eventually.of_forall fun i => by simp [Delay.basic,ticks,k]

def compile (x : Chain u) (p : Program u) : Chain u :=
  p.foldr (fun z y => (z.2.foldr label y).shift z.1) x

def lattice_op (C : Family) (i : Index) (p : Program u) (f : Obs i) : Obs i :=
  p.foldr (fun z g => tr (z.1.tick i) (z.2.foldr (fun j => attach i (C i j)) g)) f

lemma compile_fn (C : Family) (l : ℕ) (i : Index) (x : Chain u) (p : Program u) :
    (compile x p).fn C l i = lattice_op C i p (x.fn C l i) := by
  have d (q : List ℕ) (w : Chain u) : (q.foldr label w).fn C l i =
      q.foldr (fun j => attach i (C i j)) (w.fn C l i) := by
    induction q with
    | nil => rfl
    | cons j q h => simp only [List.foldr_cons,label,Chain.insert_fn,h]
  unfold compile lattice_op
  induction p with
  | nil => rfl
  | cons z p ih => rw [List.foldr_cons,List.foldr_cons,Chain.shift_fn,d,ih]


variable {R : Kernel l u C} {ω : Chain u → E}

namespace System
variable (A : System R ω)
include A
variable [CompleteSpace E]

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

def packet (q : List ℕ) : E →L[ℂ] E := (q.map A.M).prod

def execute (p : Program u) (x : E) :=
  p.foldr (fun z y => (A.flow e a).T z.1.date (A.packet z.2 y)) x

lemma runs (p : Program u) (r : Exact p) (x : Chain u) :
    A.execute e a p (ω x) = ω (compile x p) := by
  have d (q : List ℕ) (w : Chain u) : A.packet q (ω w) = ω (q.foldr label w) := by
    induction q with
    | nil => rfl
    | cons j q h =>
      change A.M j (A.packet q (ω w)) = _
      rw [h,A.insert]
      rfl
  unfold execute compile
  induction p with
  | nil => rfl
  | cons z p ih =>
    have h : A.T z.1 = (A.flow e a).T z.1.date := by
      rcases (show 0 ≤ z.1.date from bot_le).eq_or_lt with k|k
      · rw [A.at_zero (r _ List.mem_cons_self k.symm),← k]
        exact (A.zero e).symm
      exact A.physical e a z.1 k
    rw [List.foldr_cons,List.foldr_cons,ih (fun _ v => r _ (List.mem_cons_of_mem _ v)),
      d,← h,A.shift]
    rfl

theorem reading (p q : Program u) (h : Exact p) (k : Exact q) (x y : Chain u) :
    Tendsto (fun i => site l i (lattice_op C i p (x.fn C l i)) (lattice_op C i q (y.fn C l i))) u
      (𝓝 ⟪A.execute e a p (ω x),A.execute e a q (ω y)⟫_ℂ) := by
  rw [A.runs e a _ h,A.runs e a _ k,A.inner]
  simpa only [observed,compile_fn] using R.limit (compile x p) (compile y q)

end System

end Chains
end Mixed

#print axioms Mixed.Chains.exact_program
#print axioms Mixed.Chains.compile_fn
#print axioms Mixed.Chains.System.runs
#print axioms Mixed.Chains.System.reading

end YMCS.Torus.WilsonLoop.Time
