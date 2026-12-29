import PacketStep

/-!
# An error estimate for every subset without any earlier absolute masses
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


def packetTotal (n : ℕ) (R : ℝ) := 5 + packetPrice n * exp R

lemma total_pos (n : ℕ) (R : ℝ) : 0 ≤ packetTotal n R :=
  add_nonneg (by norm_num) (mul_nonneg (packet_pos n) (exp_pos _).le)

lemma local_expense {z : ℝ} (a : 0 ≤ x) (e : 0 ≤ F) (n : ℕ)
    (k : δ ≤ y) (g : z ≤ R+δ*F) (w : 2*δ*F ≤ d) :
    5*x*exp (-(y*F)) + x*(packetPrice n*exp (-d))*exp z ≤
      x * (packetTotal n R * exp (-(δ*F))) := by
  have i := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right k e))
  have j : exp (-d)*exp z ≤ exp R * exp (-(δ*F)) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [g,w]
  have h := mul_le_mul_of_nonneg_left i (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) a)
  have m := mul_le_mul_of_nonneg_left j (mul_nonneg a (packet_pos n))
  unfold packetTotal
  linarith only [h,m]

lemma Incoming.priced {ψ : Fin n → Field M → ℂ} (p : Incoming ψ w)
    (u : ∀ i, 0 ≤ w i) (T : Finset (Fin n)) :
    PricedField (∏ i ∈ T, w i) (sampleWord ψ T) := by
  have h : ∀ i, Bounded (ψ i) := fun i => ⟨(p i).1.1,w i,u i,(p i).1.2⟩
  refine ⟨(bounded_all h T).meas,fun U => ?_⟩
  rw [sampleWord,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (p i).1.2 U)

lemma Incoming.mono {ψ : Fin n → Field M → ℂ} (p : Incoming ψ w)
    {v : Fin n → ℝ} (e : ∀ i, w i ≤ v i) : Incoming ψ v :=
  fun i => ⟨(p i).1.relax (e i),(p i).2⟩

theorem packet_integral (hs : 0 ≤ s)
    (prev : GridReceipt p γ ξ A₀ C ρ i β W₀ I₀ J₀)
    (next : GridReceipt p γ ξ A₀ C ρ (i+1) F W₀
      (I₀.out (Comparison.Cut.whole l M) hs) (J₀.out Q hs))
    (loss : EdgeToll p ρ i β J₀ Q hs) (le : F ≤ β) (hρ : 0 < ρ)
    (k : δ ≤ reduced l ρ/8) (z : massPrice p A₀ C F M ≤ R+δ*F)
    (u : ∀ j, 0 ≤ w j) (a : Incoming φ w) (e : Incoming ψ w)
    (c : ConditionalStep Q s p.r₀ J₀ φ ψ w (2*δ*F)) (T : Finset (Fin n)) :
    ‖raw I₀ φ T - raw (I₀.out (Comparison.Cut.whole l M) hs) ψ T‖ ≤
      (∏ j ∈ T, w j) * (packetTotal n R * exp (-(δ*F))) := by
  have b := prod_nonneg (s:=T) (fun j _ => u j)
  exact ((c.factor a u T).normalized hs prev next loss le hρ b
    (mul_nonneg b (mul_nonneg (packet_pos _) (exp_pos _).le))
    (a.priced u T) (e.priced u T)).trans (local_expense b next.pos.le n k z le_rfl)

#print axioms total_pos
#print axioms local_expense
#print axioms Incoming.priced
#print axioms Incoming.mono
#print axioms packet_integral

end YMCS.Marked.XJ.Match.Compatible
