import SignedFiveRapid
/-! Stability under subtracting a scaled term, with explicit treatment of the complex weight. -/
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

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

variable {H G : ℝ → ℝ}

def Readable (H : ℝ → ℝ) :=
  ∀ (M : Shape) (T : Field M → ℂ), Integrable T (prior M) → ∀ t : ℝ,
    Integrable (fun V => H (failures t V) • T V) (prior M)

lemma readable_pow (m : ℕ) : Readable (fun N => N^m) :=
  fun _ _ h t => power_integrable h t m

lemma Readable.reduce (a : Readable H) (b : Readable G) (d : ℝ) :
    Readable (fun N => H N - d*G N) := by
  intro M T h t
  have s (z : ℂ) : d • z = (d:ℂ)*z := Complex.real_smul
  simp only [sub_smul,mul_smul,s]
  exact (a M T h t).sub ((b M T h t).const_mul (d:ℂ))

lemma tally_reduce (a : Readable H) (b : Readable G) (d : ℝ) (t : ℝ)
    {T : Field M → ℂ} (h : Integrable T (prior M)) :
    tally T (fun V => H (failures t V) - d*G (failures t V)) =
      tally T (fun V => H (failures t V)) - (d:ℂ) * tally T (fun V => G (failures t V)) := by
  have s (z : ℂ) : d • z = (d:ℂ)*z := Complex.real_smul
  simp only [tally,sub_smul,mul_smul,s]
  rw [integral_sub (a M T h t) ((b M T h t).const_mul (d:ℂ)),integral_const_mul]

lemma Rapid.reduce (a : Rapid l τ k L n H) (b : Rapid l τ k L n G) (p : 0 < τ)
    (u : Readable H) (v : Readable G) (d : ℝ) :
    Rapid l τ k L n (fun N => H N - d*G N) := by
  obtain ⟨C,c,x⟩ := a
  obtain ⟨D,e,y⟩ := b
  refine ⟨C+|d| * D,by positivity,fun j => ?_⟩
  filter_upwards [x j,y j] with q t w M f r a z g
  have h := t M f r a z g
  have o := w M f r a z g
  unfold tallyAt at *
  rw [tally_reduce u v _ _ (sent_int p _ _ _ _ _),sub_div,mul_div_assoc]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,add_mul,mul_assoc |d|]
  exact add_le_add h (mul_le_mul_of_nonneg_left o (abs_nonneg _))

end YMCS.Marked.Shell.LocalPhase
end
