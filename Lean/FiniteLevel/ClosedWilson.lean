import ClosedJoin
/-!
# Use the polynomial transfer at zero gauge coupling to isolate the determinant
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

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder
open Torus.Bridge Torus.Bridge.Strip Torus.Bridge.Plane
open WilsonSlice

open Torus.Vacuum.Forest.Coupling
variable {N : Shape} {n : ℕ}

def rowAt (U : Field N) (i : ℕ) : Plane.Links N :=
  fun a => U (Plane.join a.1 i,a.2.castSucc)

def bondAt (U : Field N) (i : ℕ) : Plane.Line N :=
  fun a => U (Plane.join a i,2)

lemma clock_at (e : (N 2).val = n+1) (i : Fin (n+1)) :
    Plane.clock e i = (i.val : ZMod (N 2).val) := by
  apply ZMod.val_injective
  rw [clock_val,ZMod.val_natCast_of_lt (by omega)]

lemma rows_at (e : (N 2).val = n+1) (U : Field N) :
    (fun i : Fin (n+1) => rowAt U i.val) = Plane.links e U := by
  funext i a
  change _ = U (Plane.join a.1 (Plane.clock e i),a.2.castSucc)
  rw [clock_at]
  rfl

lemma bonds_at (e : (N 2).val = n+1) (U : Field N) :
    (fun i : Fin (n+1) => bondAt U i.val) = Plane.line e U := by
  funext i a
  change _ = U (Plane.join a (Plane.clock e i),2)
  rw [clock_at]
  rfl

variable {Y : Type} [TopologicalSpace Y] {U : Y → Y → Field N}
  {A B : Plane.Links N}

lemma det_expand (e : (N 2).val = endIndex n + 1) (r : ℕ)
    (h : Glued n (fun u w => rowAt (U u w)) (fun u w => bondAt (U u w)) A B) :
    Expansion (fun w u => (dirac (U u w)).det ^ r) := by
  obtain ⟨J,f,d,b,F,a,_⟩ := unpaired (filled (Plane.Row N)) r
  have v := expanded (model (N:=N) (le_refl (0:ℝ)) 0 a) h
  simp_rw [rows_at e,bonds_at e,charged_identity e] at v
  simpa [Plane.charge,Vacuum.Forest.Coupling.polynomial,Vacuum.Forest.Coupling.plaquette] using v

theorem signed_expand (e : (N 2).val = endIndex n + 1) (k : ℤ)
    (h : Glued n (fun u w => rowAt (U u w)) (fun u w => bondAt (U u w)) A B) :
    Expansion (fun w u => determinant k (U u w)) := by
  have v := det_expand e k.natAbs h
  unfold determinant
  split
  · simpa only [Complex.star_def,map_pow] using v.conjugate
  · exact v

end SiteCut

#print axioms SiteCut.clock_at
#print axioms SiteCut.rows_at
#print axioms SiteCut.bonds_at
#print axioms SiteCut.det_expand
#print axioms SiteCut.signed_expand

end FiveBox
end YMCS.Marked.FiniteLevel
