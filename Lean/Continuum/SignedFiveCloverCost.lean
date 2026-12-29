import SignedFiveHeated
import CloverShellCount
/-! Each blade contributing to the clover can be charged at a slot of the six-cube. -/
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


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)

lemma pivot_slot (N : Shape) (i j : Axis) (s t : Bool) :
    ∃ x : Slots 6, atSlot N x = back (back (pivot N) j t) i s := by
  have h₀ (d : Axis) : ∃ y : Fin 6,
      (y.val : ZMod (N d).val) = back (back (pivot N) j t) i s d := by
    have u (k : Axis) : (Pi.single k (1 : ZMod (N k).val) : Site N) d = 0 ∨
        (Pi.single k (1 : ZMod (N k).val) : Site N) d = 1 := by
      by_cases e : d = k
      · subst d
        exact Or.inr (Pi.single_eq_same _ _)
      exact Or.inl (Pi.single_eq_of_ne e _)
    rcases u i with a|a <;> rcases u j with b|b <;> cases s <;> cases t
    all_goals
      simp [back,pivot,a,b]
      first | (refine ⟨3,?_⟩; norm_num; done) | (refine ⟨2,?_⟩; norm_num; done) |
        (refine ⟨1,?_⟩; norm_num)
  choose x e using h₀
  exact ⟨x,funext e⟩

lemma blade_cost (U : Field N) (i : Axis) (t : Corners) :
    loss (blades U (pivot N) i t) ≤ cost 6 U := by
  obtain ⟨x,e⟩ := pivot_slot N (i+1) (i+2) t.1 t.2
  have y : loss (face U (atSlot N x) (i+1) (i+2)) ≤ pointCost U (atSlot N x) :=
    single_le_sum (f:=fun j => loss (face U (atSlot N x) (j+1) (j+2)))
      (fun _ _ => (loss_range _).1) (mem_univ i)
  refine le_trans ?_ (y.trans (single_le_sum
    (f:=fun z : Slots 6 => pointCost U (atSlot _ z)) (fun _ _ => point_pos _ _) (mem_univ x)))
  rw [e]
  simp only [blades,leaf,loss,half_conj,le_refl]

lemma clover_factor (a : Wide N) (p : Label) : HeatFactor (palm N 1 p) := by
  refine ⟨?_,fun U => ?_⟩
  · simpa only [Complex.ofReal_one,div_one] using palm_box a zero_lt_one p
  rw [palm,component_eq,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg zero_le_one,
    Real.norm_eq_abs,one_mul]
  exact local_cap _ _ (blade_cost U _) (blade_cost U _)

end YMCS.Marked.Shell.LocalPhase
end
