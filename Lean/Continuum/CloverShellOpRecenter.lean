import CloverShellOpTranslate
/-! Recover arbitrary common translates of a packed configuration, keeping all exact finite-lattice center coefficients. -/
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

def shiftedPack (i : ℕ) (x : Fin n → Site N) :=
  ∃ v : Site N, Pack i (fun j => x j + v)

theorem recentered (q : Observation 1 n) (p : Fin n → Label)
    (h : 0 < i) (w : 0 < n) (e : shiftedPack i q.node)
    (j : GridRate (beta 1 q.grid.a) k i q.grid.sides B)
    (l : BandCap (beta 1 q.grid.a) k q.grid.sides C) :
    q.grid.a^(3*n) * ‖localRead k p q‖ ≤ fullPrice B (amplitude C) n ∧
    ‖localRead k p q - reducedWord k p q‖ ≤ fullPrice B (amplitude C) n * q.grid.a := by
  obtain ⟨v,t⟩ := e
  have b := beta_pos q.grid
  let c := centerList k q.grid p q.node
  have u : ∀ j, ‖c j‖ ≤ amplitude C := fun _ => mean_bound b.le l _ _
  have z := word_cost b j h w p t c u l.1
  have y := word_error b j h w p t c u l.1 (ceilingAt q.grid.a n)
  rw [full_shift b.le l.1] at z y
  rw [low_shift,cutoff_exact q.grid.pos,pow_succ] at y
  rw [← array_local,array_raw,avg_div]
  constructor
  · rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.grid.pos.le,
      mul_div_cancel₀ _ (pow_pos q.grid.pos _).ne']
    exact z
  rw [reducedWord,← sub_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg q.grid.pos.le,div_le_iff₀ (pow_pos q.grid.pos _)]
  exact y.trans_eq (by ring)

end Unpaired

end YMCS.Marked.Shell
end
