import SeparatedHistory
/-!
# Uniform exponential error from the unrestricted starting law to the terminal law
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



namespace Separated


variable {t : StartMark n} {m₀ : ℕ}

def price (n : ℕ) (R δ F : ℝ) := 2 * packetTotal n R * decay δ F

lemma price_nonneg (n : ℕ) (R δ F : ℝ) : 0 ≤ price n R δ F :=
  mul_nonneg (mul_nonneg (by norm_num) (total_pos n R)) (positive _ _).le

lemma price_zero (h : 0 < δ) (n : ℕ) (R : ℝ) : Tendsto (price n R δ) atTop (𝓝 0) := by
  unfold price
  simpa only [mul_zero] using (decay_zero h).const_mul (2 * packetTotal n R)

set_option maxHeartbeats 1000000 in
theorem Travel.compare (a : Travel δ path t ψ) (hn : n ≤ 8) (e : 2 ≤ l.val) (z : 0 < ρ)
    (h : 0 < δ) (k : δ ≤ reduced l ρ/8) (s : Inner p m₀)
    (T : Finset (Fin n)) (v : PacketRoom p A₀ C R δ r q M F)
    (y : Forest.Tall m₀ M) (u : decay δ F ≤ 1/2) :
    ‖t.read T - raw I ψ T‖ ≤ price n R δ F := by
  induction a generalizing q with
  | start _ _ => rw [StartMark.read,sub_self,norm_zero]; exact price_nonneg _ _ _ _
  | @push j M β ε Y P I J B E U old he rad sq hs form source ad loss here t f g w loc
      past pos cap left right locality space one ih =>
    have tall : Forest.Tall m₀ (Cells.fine l M) :=
      fun i => (y i).trans (Nat.le_mul_of_pos_left _ l.pos)
    have mix : ConditionalStep U.cut (heat τ ε) p.r₀ J f g w (2*δ*(β/l.val)) :=
      fun V flat => ⟨one V flat,locality.tagged form.1 source he pos left space (s M y V flat)⟩
    have nn := fun i => (pos i).le
    have step := (packet_integral hs old.here here loss (beta_before l here.pos) z
      k (v.mass here.pos) nn left right mix T).trans (absorbs nn T cap hn h here.pos R)
    have half := halve h e here.pos u
    have before := ih v.prev tall (by linarith only [half,u])
    have onehalf := mul_le_mul_of_nonneg_left half (total_pos n R)
    have tri := norm_sub_le_norm_sub_add_norm_sub (t.read T) (raw I f T)
      (raw (I.out (Comparison.Cut.whole l M) hs) g T)
    unfold price at before ⊢
    linarith only [tri,before,step,onehalf]

#print axioms price_nonneg
#print axioms price_zero
#print axioms Travel.compare

end Separated
end YMCS.Marked.XJ.Match.Compatible
