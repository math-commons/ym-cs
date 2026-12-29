import PacketHistory

/-!
# A volume condition at the final grid and a uniform summable cost
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η δ : ℝ}

variable {W₀ : Laws N} {A₀ : ℝ} {i : ℕ}

variable {φ : Fin n → Field (Cells.fine l M) → ℂ}
  {ψ : Fin n → Field M → ℂ} {w : Fin n → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin n → Ω → ℂ}

variable {G₀ κ θ D₁ : ℝ} {q : ℕ}

open YMCS.Torus.Vacuum.Slice (rateOut)
variable {Y : Field M → ℝ} {path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J}
variable {t : StartMark n}


structure PacketRoom (p : Setup l τ k) (A C R δ r : ℝ) (q : ℕ) (M : Shape) (F : ℝ) : Prop where
  floor : r*l.val^q ≤ F
  intercept : p.base+A*(Forest.count M/F^3) ≤ R
  slope : C*(Forest.count M/F^3) ≤ δ

lemma PacketRoom.mass (h : PacketRoom p A₀ C R δ r q M F) (v : 0 < F) :
    massPrice p A₀ C F M ≤ R+δ*F :=
  add_le_add h.intercept (mul_le_mul_of_nonneg_right h.slope v.le)

lemma PacketRoom.prev (h : PacketRoom p A₀ C R δ r q M (β/l.val)) :
    PacketRoom p A₀ C R δ r (q+1) (Cells.fine l M) β := by
  have e : Forest.count (Cells.fine l M)/β^3 = Forest.count M/(β/l.val)^3 := by
    rw [Forest.count_dilation,div_pow]
    field_simp
  refine ⟨?_,by rw [e]; exact h.intercept,by rw [e]; exact h.slope⟩
  rw [pow_succ,← mul_assoc]
  exact (le_div_iff₀ (by positivity : 0 < (l.val:ℝ))).mp h.floor

def costAt (n : ℕ) (l : ℕ+) (G₀ κ R δ r : ℝ) (j : ℕ) :=
  κ^n * packetTotal n R * stepSeries l (G₀^n) (δ*r) j

lemma costAt_pos (a : 0 ≤ G₀) (b : 0 ≤ κ) (n : ℕ) (l : ℕ+) (R δ r : ℝ) (j : ℕ) :
    0 ≤ costAt n l G₀ κ R δ r j :=
  mul_nonneg (mul_nonneg (pow_nonneg b _) (total_pos n R))
    (stepSeries_nonneg l (pow_nonneg a _) _ _)

lemma costAt_sum (a : 0 ≤ G₀) (b : 1 < l.val) (h : 0 < δ) (y : 0 < r)
    (n : ℕ) (κ R : ℝ) : Summable (costAt n l G₀ κ R δ r) :=
  (stepSeries_summable b (pow_nonneg a n) (mul_pos h y)).mul_left _

lemma costAt_bound (a : 1 ≤ G₀) (b : 1 ≤ κ) (h : 0 < δ)
    (v : r*l.val^q ≤ F) (u : ∀ i, 0 ≤ w i) (T : Finset (Fin n)) :
    (∏ j ∈ T, tagRates κ G₀ w (q+1) j) * (packetTotal n R * exp (-(δ*F))) ≤
      (∏ i ∈ T, w i) * costAt n l G₀ κ R δ r q := by
  have x := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left v h.le))
  have y := mul_le_mul (tag_product b a u T (q+1))
    (mul_le_mul_of_nonneg_left x (total_pos n R))
    (mul_nonneg (total_pos n R) (exp_pos _).le)
    (mul_nonneg (by positivity) (prod_nonneg (fun i _ => u i)))
  refine y.trans_eq ?_
  rw [← mul_assoc δ r]
  unfold costAt stepSeries
  ring

#print axioms PacketRoom.mass
#print axioms PacketRoom.prev
#print axioms costAt_pos
#print axioms costAt_sum
#print axioms costAt_bound

end YMCS.Marked.XJ.Match.Compatible
