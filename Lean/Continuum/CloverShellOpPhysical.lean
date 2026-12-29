import CloverShellOpWindow
/-! Discard total band levels above a logarithmic threshold even after division by the full physical scaling factor. -/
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

def ceilingAt (a : ℝ) (n : ℕ) := -64 * ((3*n+1:ℕ):ℝ) * Real.log a

lemma cutoff_exact (h : 0 < a) (n : ℕ) :
    Real.exp (-ceilingAt a n/64) = a^(3*n+1) := by
  rw [ceilingAt,show -(-64 * ((3*n+1:ℕ):ℝ) * Real.log a)/64 =
    ((3*n+1:ℕ):ℝ)*Real.log a by ring,Real.exp_nat_mul,Real.exp_log h]

def reducedWord (k : ℤ) (p : Fin n → Label) (q : Observation 1 n) :=
  lowWord (beta 1 q.grid.a) k p q.node (centerList k q.grid p q.node)
    (ceilingAt q.grid.a n) / (q.grid.a:ℂ)^(3*n)

theorem scaled_error (q : Observation 1 n) (p : Fin n → Label)
    (h : 0 < i) (w : 0 < n) (e : Pack i q.node)
    (j : GridRate (beta 1 q.grid.a) k i q.grid.sides B)
    (l : BandCap (beta 1 q.grid.a) k q.grid.sides C) :
    ‖localRead k p q - reducedWord k p q‖ ≤ fullPrice B (amplitude C) n * q.grid.a := by
  have b := beta_pos q.grid
  have v := word_error b j h w p e (centerList k q.grid p q.node)
    (fun _ => mean_bound b.le l _ _) l.1 (ceilingAt q.grid.a n)
  rw [cutoff_exact q.grid.pos,pow_succ] at v
  rw [← array_local,array_raw,avg_div,reducedWord,← sub_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg q.grid.pos.le,div_le_iff₀ (pow_pos q.grid.pos _)]
  exact v.trans_eq (by ring)

theorem scaled_size (q : Observation 1 n) (p : Fin n → Label)
    (h : 0 < i) (w : 0 < n) (e : Pack i q.node)
    (j : GridRate (beta 1 q.grid.a) k i q.grid.sides B)
    (l : BandCap (beta 1 q.grid.a) k q.grid.sides C) :
    q.grid.a^(3*n) * ‖localRead k p q‖ ≤ fullPrice B (amplitude C) n := by
  have b := beta_pos q.grid
  rw [← array_local,array_raw,avg_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg q.grid.pos.le,mul_div_cancel₀ _ (pow_pos q.grid.pos _).ne']
  exact word_cost b j h w p e (centerList k q.grid p q.node)
    (fun _ => mean_bound b.le l _ _) l.1

end Unpaired

end YMCS.Marked.Shell
end
