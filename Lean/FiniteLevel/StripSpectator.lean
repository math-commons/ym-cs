import StripEnergyTest
import LoopSlice
/-!
# Recovering arbitrary bounded spatial tests on the back strip
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}

open WilsonLoop

def forecast (r s : ℕ) (j : Fin (s+1)) : Fin (r+1+s+1) :=
  ⟨r+1+j.rev.val, by omega⟩

lemma back_links (e : (N 2).val = r+1+s+1) (U : Torus.Field N) (i : Fin (s+1)) :
    (back e U).1 i = Plane.links e U (forecast r s i) := rfl

lemma late_links (e : (N 2).val = s+1+s+1) (U : Torus.Field N) (i : Fin (s+1)) :
    (late e U).1 i = Plane.links e U (forecast s s i) := rfl

def frontIndex (s : ℕ) (i : Fin (s+1)) : Fin (s+1+s+1) := ⟨i.val,by omega⟩

lemma early_links (e : (N 2).val = s+1+s+1) (U : Torus.Field N) (i : Fin (s+1)) :
    (early e U).1 i = Plane.links e U (frontIndex s i) := rfl

lemma back_index (e : (N 2).val = r+1+s+1) (t : Date N) (p : r+1 ≤ t.val) :
    ∃ j : Fin (s+1), Plane.clock e (forecast r s j) = t := by
  have h := ZMod.val_lt t
  let i : Fin (s+1) := ⟨t.val-(r+1),by omega⟩
  refine ⟨i.rev,ZMod.val_injective _ ?_⟩
  simp only [Plane.clock_val,forecast,Fin.rev_rev]
  exact Nat.add_sub_of_le p

lemma recover_plane (e : (N 2).val = n+1) (j : Fin (n+1)) (F : Layer N 2)
    (p : Plane.clock e j = F.atSite 2) (U : Torus.Field N) :
    F.fn (Spatial.fill (Plane.links e U j)) = F.fn U := by
  apply F.depends
  intro x i w b
  have h : i.val < 2 := by fin_cases i <;> first | decide | exact (b rfl).elim
  rw [Spatial.fill,dif_pos h]
  have y : Plane.point e ((x 0,x 1),j) = x := by
    funext i
    fin_cases i
    · rfl
    · rfl
    exact p.trans w.symm
  exact congrArg (fun a => U (a,i)) y

lemma single_layer (F : Layer (rect a b r s) 2) (p : r+1 ≤ (F.atSite 2).val) :
    ∃ (g : Port a b s → ℂ) (A B : Layer (rect a b s s) 2), Continuous g ∧
      (∀ U, conj (g (back (N:=rect a b r s) (LengthChange.count a b r s) U)) = F.fn U) ∧
      (∀ U, g (early (N:=rect a b s s) (LengthChange.count a b s s) U) = A.fn U) ∧
      (∀ U, conj (g (late (N:=rect a b s s) (LengthChange.count a b s s) U)) = B.fn U) := by
  obtain ⟨i,h⟩ := back_index (LengthChange.count a b r s) (F.atSite 2) p
  let f : Plane.Links (rect a b s s) → ℂ := fun X => F.fn (Spatial.fill X)
  have c : Continuous f := F.cont.comp Spatial.fill_continuous
  have v : ∀ X, ‖f X‖ ≤ 1 := fun _ => F.bound _
  let u := LengthChange.count a b s s
  refine ⟨fun x => conj (f (x.1 i)),
    Layer.ofPlane u (frontIndex s i) (fun X => conj (f X)) (Complex.continuous_conj.comp c)
      (fun X => by rw [Complex.norm_conj]; exact v X),
    Layer.ofPlane u (forecast s s i) f c v,?_,?_,fun _ => rfl,?_⟩
  · exact Complex.continuous_conj.comp (c.comp (by fun_prop))
  · intro U
    exact (Complex.conj_conj _).trans (recover_plane _ _ F h U)
  intro U
  exact Complex.conj_conj _

#print axioms back_links
#print axioms back_index
#print axioms recover_plane
#print axioms single_layer

end YMCS.Marked.FiniteLevel.Flow.Strips
