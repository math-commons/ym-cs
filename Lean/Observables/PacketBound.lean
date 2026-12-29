import PacketBudget

/-!
# Uniform marked expectations after any number of steps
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


set_option maxHeartbeats 640000 in
theorem Carries.compare (c : Carries κ G₀ δ w path q t ψ)
    (e : 1 < l.val) (z : 0 < ρ) (a : 1 ≤ G₀) (b : 1 ≤ κ)
    (h : 0 < δ) (k : δ ≤ reduced l ρ/8) (y : 0 < r)
    (u : ∀ i, 0 ≤ w i) (T : Finset (Fin n))
    (v : PacketRoom p A₀ C R δ r q M F) :
    ‖t.read T - raw I ψ T‖ +
      (∏ i ∈ T, w i) * ∑ j ∈ range q, costAt n l G₀ κ R δ r j ≤
        (∏ i ∈ T, w i) * ∑' j, costAt n l G₀ κ R δ r j := by
  have a₀ := zero_le_one.trans a
  have b₀ := zero_le_one.trans b
  induction c with
  | start _ j _ =>
    rw [StartMark.read,sub_self,norm_zero,zero_add]
    exact mul_le_mul_of_nonneg_left
      ((costAt_sum a₀ e h y n κ R).sum_le_tsum (range j)
        (fun t _ => costAt_pos a₀ b₀ n l R δ r t))
      (prod_nonneg (fun i _ => u i))
  | @push j M β ε Y P I J B E U old he rad sq hs form source ad loss here q t f g past ok mix ih =>
    have step := packet_integral hs old.here here loss (beta_before l here.pos) z
      k (v.mass here.pos) (tagRates_pos b₀ a₀ u _) past.current
      (ok.mono (tagRates_le b₀ a u q)) mix T
    have one := step.trans (costAt_bound a b h v.floor u T)
    have more := ih v.prev
    rw [sum_range_succ,mul_add] at more
    have tri := norm_sub_le_norm_sub_add_norm_sub (t.read T) (raw I f T)
      (raw (I.out (Comparison.Cut.whole l M) hs) g T)
    linarith only [tri,more,one]

def finalCost (n : ℕ) (l : ℕ+) (G₀ κ R δ r U : ℝ) :=
  (∑' j, costAt n l G₀ κ R δ r j) + κ^n * (1+exp (R+δ*U))

lemma finalCost_pos (a : 0 ≤ G₀) (b : 0 ≤ κ) (n : ℕ) (l : ℕ+) (R δ r U : ℝ) :
    0 ≤ finalCost n l G₀ κ R δ r U :=
  add_nonneg (tsum_nonneg (costAt_pos a b n l R δ r)) (by positivity)

theorem Carries.bound (c : Carries κ G₀ δ w path 0 t ψ)
    (e : 1 < l.val) (z : 0 < ρ) (a : 1 ≤ G₀) (b : 1 ≤ κ)
    (h : 0 < δ) (k : δ ≤ reduced l ρ/8) (y : 0 < r)
    (u : ∀ i, 0 ≤ w i) (T : Finset (Fin n))
    (v : PacketRoom p A₀ C R δ r 0 M F) (d : F ≤ D₁) :
    ‖t.read T‖ ≤ (∏ i ∈ T, w i) * finalCost n l G₀ κ R δ r D₁ := by
  have a₀ := zero_le_one.trans a
  have b₀ := zero_le_one.trans b
  have step := c.compare e z a b h k y u T v
  rw [range_zero,sum_empty,mul_zero,add_zero] at step
  have terminal : ‖raw I ψ T‖ ≤ (∏ i ∈ T, tagRates κ G₀ w 0 i) *
      (1+exp (massPrice p A₀ C F M)) :=
    (c.current.priced (tagRates_pos b₀ a₀ u 0) T).terminal
      (prod_nonneg (fun i _ => tagRates_pos b₀ a₀ u 0 i)) path.here z
  have expense := (v.mass path.here.pos).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left d h.le) R)
  have f := tag_product b a u T 0
  rw [pow_zero,mul_one] at f
  have t₁ := terminal.trans (mul_le_mul f
    (add_le_add_right (exp_le_exp.mpr expense) 1) (by positivity)
    (mul_nonneg (pow_nonneg b₀ _) (prod_nonneg (fun i _ => u i))))
  rw [finalCost,mul_add]
  exact (norm_le_norm_sub_add (t.read T) (raw I ψ T)).trans
    (add_le_add step (t₁.trans_eq (by ring)))

#print axioms Carries.compare
#print axioms finalCost_pos
#print axioms Carries.bound

end YMCS.Marked.XJ.Match.Compatible
