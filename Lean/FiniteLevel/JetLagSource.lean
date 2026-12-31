import JetLagField
/-!
# The deviations that entered at least n integrations ago
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2} {d e : Frame r X z} {n : ℕ}


structure Old (d : Frame r X z) (n : ℕ) where
  mark : ∀ i, Stored d i (factor l n * r.oddLeaf z d.scale)
  bond : Stored d 0 (factor l n * r.oddBond z d.scale)

namespace Old
def fresh (x : Reference d) (y : RealBond d) : Old d 0 where
  mark i := ⟨fun U => d.state.φ i U - x.φ i U,
    valid_subtract (d.state.regular i) (x.regular i),by simpa [factor] using x.error i⟩
  bond := ⟨fun U => d.state.ψ U - y.ψ U,valid_subtract d.state.valid y.valid,
    by simpa [factor] using y.error⟩

def move (q : d = e) (f : Old d n) : Old e n := q ▸ f

def read (f : Old d n) (x : d.Point) (j : Option (Fin 2)) :=
  match j with
  | none => f.bond.value x
  | some i => (f.mark i).value x

lemma move_read (q : d = e) (f : Old d n) (x : e.Point) (j : Option (Fin 2)) :
    (move q f).read x j = f.read (Frame.move q.symm x) j := by
  subst e
  rfl

variable (v : Passage r X z ρ) (f : Old v.first n)

def push : Old v.last (n+1) where
  mark i := Stored.push v (f.mark i) _ (v.w.leaf_decrease n).le
  bond := Stored.push v f.bond _ (v.w.bond_decrease n)

lemma push_read (x : v.last.Point) (j : Option (Fin 2)) :
    (push v f).read x j = f.read (v.back x) j := by
  cases j
  · exact Stored.push_value v f.bond (v.w.bond_decrease n) x
  exact Stored.push_value v _ (v.w.leaf_decrease n).le x

#print axioms fresh
#print axioms push_read
end Old
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
