import SignedFivePitch
/-! A cyclic displacement, uniform in the positions and across the seam. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}
variable {b : ℕ}

theorem cut_pitch [NeZero b] (r : ℕ) (x : Fin n → ZMod b)
    (w : (gridSize r n+1)*Unpaired.reserve (gridSize r n) i ≤ b) :
    ∃ (z : ZMod b) (v u : Fin n → ℕ), ∀ j,
      x j + z = ((Unpaired.width (gridSize r n) * v j + u j : ℕ) : ZMod b) ∧
      u j+(r+1) ≤ Unpaired.width (gridSize r n) ∧
      Unpaired.width (gridSize r n) * (v j+1) + 2*i < b := by
  have y := grid_ge r n
  have g := (Nat.mul_le_mul_right _ (show n+1 ≤ gridSize r n+1 by omega)).trans w
  obtain ⟨k,h,a,q⟩ := gap (by unfold Unpaired.reserve; omega) g (fun d => (x d).val)
  choose l f₁ c using fun j => cut_gap (x j).val k h (x j).val_lt (q j) a
  obtain ⟨p,t,v,u,d⟩ := fit_pitch r l
  refine ⟨(p:ZMod b)-k,v,u,fun j => ⟨?_,(d j).2,?_⟩⟩
  · rw [← (d j).1,Nat.cast_add,c,ZMod.natCast_zmod_val]
    abel
  have f := f₁ j
  have e := (d j).1
  rw [Nat.mul_add,Nat.mul_one]
  unfold Unpaired.reserve at f
  omega

def Arranged (r i : ℕ) (x : Fin n → Site N) (z : Site N) (y u : Fin n → Index) :=
  ∀ j d, x j d + z d = ((Unpaired.width (gridSize r n) * y j d + u j d : ℕ) : ZMod (N d).val) ∧
    u j d+(r+1) ≤ Unpaired.width (gridSize r n) ∧
    Unpaired.width (gridSize r n) * (y j d+1) + 2*i < (N d).val

lemma arrange (r : ℕ) (x : Fin n → Site N)
    (a : ∀ d, (gridSize r n+1)*Unpaired.reserve (gridSize r n) i ≤ (N d).val) :
    ∃ z y u, Arranged r i x z y u := by
  choose z y u h using fun d => cut_pitch r (fun j => x j d) (a d)
  exact ⟨z,fun j d => y d j,fun j d => u d j,fun j d => h d j⟩

lemma layout_at {x : Fin n → Site N} {b : Site N} {v w : Fin n → Index}
    (a : Arranged m i x b v w) (h : r+1 = Unpaired.width (gridSize m n)) (u : Fin n → Probe) (U : Field N) :
    Unpaired.sample N (together univ (distribute r v (fun j => carried (w j) (u j)))) U =
      ∏ j, placed (x j + (b+pivot N)) (u j) U := by
  simp only [Unpaired.sample,together,Complex.ofReal_prod,distributed,h,placed]
  simp only [carried,
    Torus.Bridge.Strip.Mask.pull,travel_field]
  refine prod_congr rfl fun j _ => ?_
  have l : Unpaired.locate N (fun d => Unpaired.width (gridSize m n) * v j d + w j d) = x j+b :=
    funext fun d => (a j d).1.symm
  rw [l,← add_assoc,add_sub_cancel_right]


end YMCS.Marked.Shell.LocalPhase
end
