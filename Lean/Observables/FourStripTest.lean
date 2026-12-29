import FourStripSum

/-!
# A fixed coefficient matrix acts on single and ordered double words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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
variable {e : v = r+1+s} {o : t = n+1+r} {q : u = t+1+v}
variable {W Z : Fin m → StateWord} {M : Grid m}

abbrev Idx (m : ℕ) := Fin m × Fin m

def coeff (M : Grid m) (i j : Fin m) (p : Idx m) := M i p.1 * M j p.2
def simple (M A : Grid m) : Grid m := fun i j => contract (M i) (M j) A
def block (M : Grid m) (D : Idx m → Idx m → ℂ) : Grid m :=
  fun i j => contract (coeff M i j) (coeff M i j) D

def Test (M : Grid m) (ρ : ℝ) (D : Idx m → Idx m → ℂ) (A B C F : Grid m) :=
  Cross ρ (block M D) (simple M A) (simple M B) (simple M C) (simple M F)

variable {α : Type} {J : Filter α} {ρ : ℝ} {ρ' : α → ℝ} {A B C F : Grid m}
  {D : Idx m → Idx m → ℂ} {A' B' C' F' : α → Grid m} {D' : α → Idx m → Idx m → ℂ}

lemma contract_limit {Z : α → ι → ι → ℂ} {U : ι → ι → ℂ} (x y : ι → ℂ)
    (z : ∀ i j, Tendsto (fun a => Z a i j) J (𝓝 (U i j))) :
    Tendsto (fun a => contract x y (Z a)) J (𝓝 (contract x y U)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (z i j).const_mul _

lemma Test.limit [J.NeBot] (w : Tendsto ρ' J (𝓝 ρ))
    (z : ∀ i j, Tendsto (fun a => D' a i j) J (𝓝 (D i j)))
    (a : CrossTrace.Tracks J A' A) (b : CrossTrace.Tracks J B' B)
    (c : CrossTrace.Tracks J C' C) (d : CrossTrace.Tracks J F' F)
    (h : ∀ᶠ x in J, Test M (ρ' x) (D' x) (A' x) (B' x) (C' x) (F' x)) :
    Test M ρ D A B C F :=
  Cross.limit (E':=fun x => block M (D' x)) (A':=fun x => simple M (A' x))
    (B':=fun x => simple M (B' x)) (C':=fun x => simple M (C' x)) (D':=fun x => simple M (F' x))
    w (fun _ _ => contract_limit _ _ z) (fun _ _ => contract_limit _ _ a)
    (fun _ _ => contract_limit _ _ b) (fun _ _ => contract_limit _ _ c)
    (fun _ _ => contract_limit _ _ d) h

#print axioms contract_limit
#print axioms Test.limit

end YMCS.Marked.InfiniteBox.FourStrip
