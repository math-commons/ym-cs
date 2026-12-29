import SignedFivePremium
/-! Choose the gain in the conditional estimate and the cost per exceptional link. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

open Real Torus.Vacuum.Slice
variable {K : ℝ}

def feePower (w n j : ℕ) := 4*w*(n+4)+(j+1)
def linkFee (q : Mesh 1) (w n j : ℕ) := (q.a^feePower w n j)⁻¹
def quietPower (w n j : ℕ) := 4*w*n+j

lemma linkFee_pos (q : Mesh 1) (w n j : ℕ) : 0 < linkFee q w n j :=
  inv_pos.mpr (pow_pos q.pos _)

lemma quiet_credit (q : Mesh 1) (w n j : ℕ) :
    surcharge q w n * q.a^(quietPower w n j + 1) = q.a^(j+1) := by
  rw [surcharge,quietPower,add_assoc,pow_add,inv_mul_cancel_left₀ (pow_pos q.pos _).ne']

lemma link_credit (p : q.a ≤ 1) (w n j : ℕ) (b : 0 < m) (h : d ≤ 4*m) :
    surcharge q w (n+d) ≤ q.a^(j+1) * (linkFee q w n j)^m := by
  have v := q.pos
  rw [linkFee,inv_pow,← pow_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity),surcharge,
    inv_mul_le_iff₀ (by positivity),← pow_add]
  apply pow_le_pow_of_le_one v.le p
  unfold feePower
  have e : n+d ≤ (n+4)*m := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right n b) h
  rw [add_mul,mul_assoc (4*w)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ e) (Nat.le_mul_of_pos_right _ b)

lemma not_quiet {W : Field M} (b : ¬ quiet W ρ) : 0 < (rough W ρ).card := by
  unfold quiet at b
  push Not at b
  obtain ⟨e,h⟩ := b
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩

end YMCS.Marked.Shell.LocalPhase
end
