import CornerSizes

/-!
# The same row inequalities in any chosen axis
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}

lemma rotate (h : Proper P) (w : Continuous f) (β : ℝ) (l : ℕ) (L : Axis → ℕ) :
    single β l (L ∘ P) f = single β l L (rename P f) := h β l (box L) f w

lemma read (v : 0 ≤ β) (l : ℕ) (L : Axis → ℕ) (z : Local r d f) (w : Continuous f)
    (u : 0 < i) (e : Chart.span r i ≤ L d) :
    single β l L f ^ (2*i) ≤
      single β l (Function.update L d (Chart.span r i)) (tile r d i f) *
        exp (resize β l L d (Chart.span r i)) := by
  obtain ⟨P,p,m⟩ := point d
  have a := z.rename P
  rw [m] at a
  let K := L ∘ P.symm
  have g : K ∘ P = L := funext fun x => congrArg L (P.symm_apply_apply x)
  rw [← g] at e ⊢
  rw [Function.comp_apply,m] at e
  rw [rotate p w,resize,update _ _ m,spin_log v,spin_log v,Function.comp_apply,m,
    rotate p (tile_cont w ..),rename_tile,m]
  unfold logZ single
  rw [reshape,chart]
  exact row v _ _ _ a (rename_cont w P) u e

lemma fold (v : 0 ≤ β) (l : ℕ) (L : Axis → ℕ) (z : Local r d f) (w : Continuous f)
    (u : 0 < i) :
    total β l (Function.update L d (Chart.span r i)) (tile r d i f) ≤
      total β l (Function.update L d (Chart.span r 1)) (tile r d 1 f)^i := by
  obtain ⟨P,p,m⟩ := point d
  have a := z.rename P
  rw [m] at a
  let K := L ∘ P.symm
  have g : K ∘ P = L := funext fun x => congrArg L (P.symm_apply_apply x)
  rw [← g,update _ _ m,update _ _ m,spin_total v _ _ p (tile_cont w ..),
    spin_total v _ _ p (tile_cont w ..),rename_tile,rename_tile,m]
  unfold total
  rw [reshape,reshape]
  exact shrink v _ _ _ a (rename_cont w P) u

#print axioms rotate
#print axioms read
#print axioms fold

end YMCS.Marked.Corner
