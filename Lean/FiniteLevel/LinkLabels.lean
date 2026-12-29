import LinkComparison
/-!
# A finite family of bounded link functions closed under inversion and conjugation
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

structure Sources (N : Shape) where
  fn : Place N → SU → ℂ
  cont : ∀ i, Continuous (fn i)
  bound : ∀ i g, ‖fn i g‖ ≤ 1

abbrev Label (N : Shape) := Option (Place N × Bool × Bool)
abbrev Labels (N : Shape) := Place N → Label N

def occupied (l : Labels N) : Pattern N := fun e => (l e).isSome

def alter (d : Bool) : Label N → Label N
  | none => none
  | some (i,r,s) => some (i,if d then !r else r,!s)

lemma alter_twice (d : Bool) (x : Label N) : alter d (alter d x) = x := by
  rcases x with _ | ⟨i,r,s⟩
  · rfl
  · cases d <;> simp [alter]

lemma alter_occ (d : Bool) (x : Label N) : (alter d x).isSome = x.isSome := by
  rcases x with _ | ⟨i,r,s⟩ <;> rfl

namespace Sources
variable (F : Sources N)
def useAt : Label N → SU → ℂ
  | none, _ => 1
  | some (i,r,s), g =>
    let y := F.fn i (if r then g⁻¹ else g)
    if s then conj y else y

lemma cont_at (x : Label N) : Continuous (F.useAt x) := by
  rcases x with _ | ⟨i,r,s⟩
  · exact continuous_const
  have t := F.cont i
  cases r <;> cases s
  · exact t
  · exact Complex.continuous_conj.comp t
  · exact t.comp continuous_inv
  · exact Complex.continuous_conj.comp (t.comp continuous_inv)

lemma bound_at (x : Label N) (g : SU) : ‖F.useAt x g‖ ≤ 1 := by
  rcases x with _ | ⟨i,r,s⟩
  · simp [useAt]
  cases s <;> simp [useAt,F.bound]

lemma reflected (d : Bool) (x : Label N) (g : SU) :
    conj (F.useAt (alter d x) g) = F.useAt x (if d then g⁻¹ else g) := by
  rcases x with _ | ⟨i,r,s⟩
  · simp [alter,useAt]
  cases d <;> cases r <;> cases s <;> simp [alter,useAt]
end Sources

end SiteCut

#print axioms SiteCut.alter_twice
#print axioms SiteCut.alter_occ
#print axioms SiteCut.Sources.cont_at
#print axioms SiteCut.Sources.bound_at
#print axioms SiteCut.Sources.reflected

end FiveBox
end YMCS.Marked.FiniteLevel
