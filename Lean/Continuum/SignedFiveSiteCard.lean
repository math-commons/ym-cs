import SignedFiveCellPower
/-! The size of any selected family is at most the number of sites. -/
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
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

lemma CellFamily.index_small (a : CellFamily N r i t x u₀) (z : ι) (d : Axis) :
    x z d < (N d).val := by
  have h := a.fit z d
  have y := Nat.le_mul_of_pos_left (x z d + 1) (by omega : 0 < radius r + 1)
  omega

lemma CellFamily.card (a : CellFamily N r i t x u₀) (A : Finset ι) :
    (A.card:ℝ) ≤ Forest.count N := by
  let z := fun j : A => locate N (x j)
  have e (j : A) (d : Axis) : (z j d).val = x j d := by
    simp only [z,locate,ZMod.val_natCast,Nat.mod_eq_of_lt (a.index_small j d)]
  have f : Function.Injective z := by
    intro j b y
    apply Subtype.ext
    apply a.inj
    funext d
    rw [← e,← e,y]
  have u := Fintype.card_le_of_injective z f
  rw [Fintype.card_coe] at u
  unfold Forest.count
  exact_mod_cast u

lemma site_rate (L : Period) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, 2 * Forest.count q.sides * q.a^4 ≤ 1 := by
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  have y := (((MarkFlow.ratio_limit x).const_mul (2*4^3)).mul (spacing L))
  rw [mul_zero] at y
  filter_upwards [y.eventually (gt_mem_nhds zero_lt_one)] with q b
  refine le_trans (le_of_eq ?_) b.le
  have z := q.pos
  simp only [id_eq,beta,mul_one]
  field_simp

end YMCS.Marked.Shell.LocalPhase
end
