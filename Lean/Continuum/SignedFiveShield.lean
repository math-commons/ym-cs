import SignedFiveLock
/-! A signed estimate stable under an arbitrary exceptional set. -/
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
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

def Shield (q : Mesh 1) (r : ℕ) (t : ℝ) (w j : ℕ) (F : Field N → ℂ) (z : ℂ) :=
  ∀ (E : Finset (Site N)) (Y : Site N → Comparison.Test N), Mild r t E Y →
    ‖z - inspect F (hit Y univ)‖ ≤ surcharge q w E.card * q.a^(j+1)

def nullAt (N : Shape) (x : Site N) :=
  if x = 0 then (Comparison.Test.sure N).rest else Comparison.Test.sure N

lemma null_mild (N : Shape) (r : ℕ) (t : ℝ) :
    Mild r t {0} (nullAt N) := by
  constructor
  · intro x U V _
    unfold nullAt
    split <;> rfl
  intro x b U _
  rw [nullAt,if_neg (mt mem_singleton.mpr b)]
  rfl

lemma Shield.price (b : Shield q r t w j F z₀) :
    ‖z₀‖ ≤ surcharge q w 1 * q.a^(j+1) := by
  have a := b _ _ (null_mild N r t)
  have e (U : Field N) : (hit (nullAt N) univ).w U = 0 := by
    rw [hit]
    exact prod_eq_zero (mem_univ 0) (by simp [nullAt,Comparison.Test.rest,Comparison.Test.sure])
  simpa only [inspect,e,zero_smul,integral_zero,sub_zero,card_singleton] using a

lemma charge_join (q : Mesh 1) (w d r n : ℕ) :
    surcharge q w (d+r*n) = surcharge q w d * (surcharge q w r)^n := by
  rw [surcharge,surcharge,surcharge,inv_pow,← pow_mul,Nat.mul_add,
    ← Nat.mul_assoc (4*w) r n,pow_add,mul_inv_rev,mul_comm]

lemma exposure_cost (o : ℕ+) (r : ℕ) (W : Field M) (ρ : ℝ) (D : Finset (Site M)) :
    (exposure o r W ρ D).card ≤ D.card + (volumeSlots r+1)*(rough W ρ).card :=
  card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((touched_cost _ _ _).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) _))

end YMCS.Marked.Shell.LocalPhase
end
