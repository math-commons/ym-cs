import PhysicalVolumes
/-!
# Exact cancellation of the shared reference normalization at different volumes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

def value (N : Shape) (k : ℤ) (β : ℝ) := log (Z N β k).re

def balance (N M : Shape) (k : ℤ) (β : ℝ) :=
  fraction M N * value N k β - fraction N M * value M k β

lemma charge (w : EvenBox N) (a : Above 0 β) (k : ℤ) :
    Five.readLog 1 k (chart N β) =
      value N k β - V N * ((4/β)^3 / (4/β * ((anchor a).choose.val:ℝ))^3 *
        log (Z (cube (anchor a).choose) β k).re) := by
  have z : beta 1 (4/β) = β := by unfold beta; have := a.pos; field_simp
  rw [Five.readLog,subtract_log (positive_trace k) one_pos,Complex.ofReal_re,log_exp,
    physicalLog,referenceLog,volumeRatio,chart,dif_pos ⟨w,a⟩]
  simp only [lengths,z,real_volume,value]
  ring

theorem eliminate (w : EvenBox N) (v : EvenBox M) (a : Above 0 β) (k : ℤ) :
    fraction M N * Five.readLog 1 k (chart N β) -
      fraction N M * Five.readLog 1 k (chart M β) = balance N M k β := by
  rw [charge w a k,charge v a k,balance,fraction,fraction,add_comm (V M)]
  ring

def comparison (P : Period → ℝ) (L H : Period) :=
  amount H / (amount H + amount L) * ObservationGrid.relative P 1 L -
    amount L / (amount L + amount H) * ObservationGrid.relative P 1 H

theorem Family.balance_limit (q : Family lmt W b L) (w : Family lmt U b H)
    (p : Candidate 1 k P) :
    Tendsto (fun i => balance (W i) (U i) k (b i)) lmt (𝓝 (comparison P L H)) := by
  refine (((w.portion q).mul (q.log_value p)).sub
    ((q.portion w).mul (w.log_value p))).congr' ?_
  filter_upwards [q.good,w.parity] with i e a
  exact eliminate e.1 a e.2 k

#print axioms charge
#print axioms eliminate
#print axioms Family.balance_limit

end Physical

end YMCS.Marked.FiniteLevel.Flow
