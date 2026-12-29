import CloverShellCoarseSheet
/-! Reorder the lattice translations so the time strips can be assembled last. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {S₀ : Finset (Fin n)} {u : Fin n → Probe} {z : Fin n → ℝ}
variable {v w : Fin n → Index} {h l : ℕ}

lemma walk_time (s : ℕ) (f : Probe) : moveBy s f = walk 2 s f := by
  apply same
  intro U
  have w : later s U = travel (Pi.single 2 s) U := by
    funext x
    simp only [later,travel]
    refine congrArg (fun y => U (y,x.2)) ?_
    funext d
    by_cases a : d = 2 <;> simp [advance,a]
  exact congrArg f.f w

lemma sweep_times (r : ℕ) (v : Fin n → Index) (u : Fin n → Probe) :
    sweep r 0 univ (fun j => v j 2) (sheet r v u) = together univ (distribute r v u) := by
  unfold sweep
  refine congrArg (together univ) ?_
  funext j
  simp only [distribute,sheet,march,Nat.sub_zero,walk_time,walk,joined]
  congr 1
  ac_rfl

theorem segment_sheets (p : 0 < s)
    (l₂ : ∀ j, (r+1)*(v j 2+1) < s)
    (a : ∀ A : Finset (Fin n), A.Nonempty → block r 2 (together A (sheet r v u)) ∧
      P (together A (sheet r v u)) A.card (∑ j ∈ A, z j)) :
    Segment r s P (together univ (distribute r v u)) n (∑ j, z j) := by
  have w := row_sweep (b:=0) (x:=fun j => v j 2) (S:=univ) (z:=z)
    (u:=sheet r v u) (P:=P) (r:=r) p (fun j _ => Nat.zero_le _)
    (fun j _ => by simpa only [Nat.sub_zero] using l₂ j) (fun A _ _ _ g => a A g)
  simpa only [sweep_times,card_univ,Fintype.card_fin] using w
end Unpaired

end YMCS.Marked.Shell
end
