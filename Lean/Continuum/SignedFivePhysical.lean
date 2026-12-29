import SignedFiveWord
/-! All powers of the physical spacing, with no separation condition on the observed fields. -/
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

variable {l c : ℝ}

def gatedWord (k : ℤ) (p : Fin n → Label) (v : ℝ) (o : Observation 1 n) :=
  intrinsic (beta 1 o.grid.a) k o.node v p / (o.grid.a:ℂ)^(3*n)

def wordFactor (n : ℕ) (C : ℝ) := ((n:ℝ)+1)*(4*(C+2))^n

lemma word_scale (C : ℝ) (j n : ℕ) (o : Mesh 1) :
    ((n:ℝ)+1)*o.a^(j+4*n+1)*markScale C (beta 1 o.a)^n/o.a^(3*n) =
      wordFactor n C * o.a^(j+1) := by
  have y := o.pos
  rw [markScale,beta,mul_one,wordFactor,
    show j+4*n+1 = j+1+n+3*n by omega,pow_add _ (j+1+n),pow_add _ (j+1) n,
    mul_pow (4/o.a),div_pow,mul_pow (4:ℝ)]
  field_simp

theorem Joint.word {o : Observation 1 n} {j : ℕ}
    (q : Joint (beta 1 o.grid.a) k o.node v C (o.grid.a^(j+4*n+1))) (b : 1 ≤ C)
    (a : o.grid.a ≤ 1) (h : Wide o.grid.sides) (p : Fin n → Label) :
    ‖gatedWord k p v o - localRead k p o‖ ≤ wordFactor n C * o.grid.a^(j+1) := by
  have y := q.clovers b (pow_le_one₀ o.grid.pos.le a) h (beta_pos o.grid) p
  rw [gatedWord,← array_local,array_raw,avg_div,← sub_div,norm_div,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg o.grid.pos.le]
  exact (div_le_div_of_nonneg_right y (pow_pos o.grid.pos _).le).trans_eq (word_scale C j n _)

end YMCS.Marked.Shell.LocalPhase
end
