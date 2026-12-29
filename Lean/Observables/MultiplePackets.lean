import MultipleLimit

/-!
# Finite superpositions of clover words and products
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]

inductive Packet where
  | atom (w : StateWord)
  | plus (x y : Packet)
  | weight (a : ℂ) (x : Packet)

def run (φ : StateWord → E) : Packet → E
  | .atom w => φ w
  | .plus x y => run φ x + run φ y
  | .weight a x => a • run φ x

def flatMap (f : StateWord → Packet) : Packet → Packet
  | .atom w => f w
  | .plus x y => .plus (flatMap f x) (flatMap f y)
  | .weight a x => .weight a (flatMap f x)

def dual : Packet → Packet
  | .atom w => .atom w
  | .plus x y => .plus (dual x) (dual y)
  | .weight a x => .weight (conj a) (dual x)

def combine (f : StateWord → StateWord → Packet) (u v : Packet) :=
  flatMap (fun x => flatMap (f x) v) u

def far (L : ℝ) := combine (fun x y => .atom (merge x y L))

def cell (u v : Packet) :=
  combine (fun x y => .weight (InfiniteBox.sign y.data) (.atom (cardPair x y))) u (dual v)

def wait (t : ℝ≥0) := flatMap (fun x => .atom (advance x t))

def rightUnit := Packet.atom empty

omit [CompleteSpace E] in
lemma run_flat (φ : StateWord → E) (f : StateWord → Packet) (u : Packet) :
    run φ (flatMap f u) = run (fun x => run φ (f x)) u := by
  induction u with
  | atom => rfl
  | plus _ _ i j => simp only [run,flatMap,i,j]
  | weight _ _ i => simp only [run,flatMap,i]

omit [CompleteSpace E] in
lemma run_add (f g : StateWord → E) (u : Packet) :
    run (fun w => f w + g w) u = run f u + run g u := by
  induction u with
  | atom => rfl
  | plus _ _ i j => simp only [run,i,j]; abel
  | weight _ _ i => simp only [run,i,smul_add]

omit [CompleteSpace E] in
lemma run_smul (f : StateWord → E) (a : ℂ) (u : Packet) :
    run (fun w => a • f w) u = a • run f u := by
  induction u with
  | atom => rfl
  | plus _ _ i j => simp only [run,i,j,smul_add]
  | weight _ _ i => simp only [run,i]; exact smul_comm _ _ _

omit [CompleteSpace E] in
lemma run_map (φ : StateWord → E) (B : E →L[ℂ] E) (u : Packet) :
    B (run φ u) = run (fun x => B (φ x)) u := by
  induction u with
  | atom => rfl
  | plus _ _ i j => simp only [run,map_add,i,j]
  | weight _ _ i => simp only [run,map_smul,i]

omit [CompleteSpace E] in
lemma run_comb (φ : StateWord → E) (f : StateWord → StateWord → Packet) (u v : Packet) :
    run φ (combine f u v) = run (fun w => run (fun y => run φ (f w y)) v) u := by
  simp only [combine,run_flat]

omit [CompleteSpace E] in
lemma shift_run (g : Theory l A φ) (t : ℝ≥0) (u : Packet) :
    run φ (wait t u) = A.T t (run φ u) := by
  simp only [wait,run_flat,run_map,run,g.shifts.2]

omit [CompleteSpace E] in
lemma run_dense (g : Theory l A φ) : Dense (Set.range (run φ)) := by
  apply g.products.dense.mono
  intro x h
  induction h using Submodule.span_induction with
  | mem x i => obtain ⟨v,rfl⟩ := i; exact ⟨.atom v,rfl⟩
  | zero => exact ⟨.weight 0 rightUnit,zero_smul ℂ _⟩
  | add _ _ _ _ i j =>
    obtain ⟨u,rfl⟩ := i
    obtain ⟨v,rfl⟩ := j
    exact ⟨.plus u v,rfl⟩
  | smul a _ _ i =>
    obtain ⟨u,rfl⟩ := i
    exact ⟨.weight a u,rfl⟩

#print axioms run_flat
#print axioms run_add
#print axioms run_smul
#print axioms run_map
#print axioms run_comb
#print axioms shift_run
#print axioms run_dense

end YMCS.Marked.InfiniteBox.Multiples
