import TwinOffset
/-!
# Move independent link noise through any number of straight contractions
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Axes
open YMCS.TreeQuotient (segment)
open Prediction YMCS.LatticePaths
variable {x : Site N} {i : Axis}

lemma intertwine (U Z : Field (Cells.fine l N)) (H : Field N) (x : Site N) (i : Axis)
    {m : ℕ} (h : m ≤ l.val) :
    run (changeBy l U H * Z * (changeBy l U H)⁻¹ * U) i (Cells.start l x) m =
      H (x,i) * run Z i (Cells.start l x) m * (H (x,i))⁻¹ * run U i (Cells.start l x) m := by
  induction m with
  | zero =>
    have e (Y : Field (Cells.fine l N)) : run Y i (Cells.start l x) 0 = 1 := rfl
    simp only [e,mul_one,mul_inv_cancel]
  | succ m ih =>
    have t : m < l.val := h
    rw [append,ih t.le,append,append]
    simp only [Pi.mul_apply, Pi.inv_apply, show Cells.start l x + m • d (Cells.fine l N) i = alongAt l x i m by rfl, at_change U H x i t]
    group

def Carries (T : Field M → Field N) : Prop :=
  ∀ (U : Field M) (H : Field N), ∃ K : Field M,
    ∀ Z, T (K*Z*K⁻¹*U) = H*T Z*H⁻¹*T U

lemma Carries.comp {S : Field L → Field M} (t : Carries T) (s : Carries S) :
    Carries (T ∘ S) := by
  intro U H
  obtain ⟨A,hA⟩ := t (S U) H
  obtain ⟨K,hK⟩ := s U A
  exact ⟨K,fun Z => by simp only [Function.comp_apply,hK,hA]⟩

theorem straight_carries (l : ℕ+) (N : Shape) : Carries (Forest.straight l N) := by
  intro U H
  refine ⟨changeBy l U H,fun Z => ?_⟩
  funext e
  exact intertwine U Z H e.1 e.2 le_rfl

theorem project_carries (l : ℕ+) (N : Shape) (j : ℕ) : Carries (project l N j) := by
  induction j with
  | zero => exact fun _ H => ⟨H,fun _ => rfl⟩
  | succ j ih => exact ih.comp (straight_carries _ _)

#print axioms project_carries

end Axes

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
