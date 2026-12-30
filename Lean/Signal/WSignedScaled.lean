import WSignalTariff
import WilsonPhysical
/-! The conditional error in physical variables. Only the terminal angular term survives at zero inverse coupling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
namespace Signal
open PairSum
open YMCS.Torus.WilsonLoop.Profile
open YMCS.Torus.WilsonLoop.Marked.Ball.Selection
variable {l : ℕ+} {m H : ℝ} (s : Scale l m H) (δ w b σ : ℝ) (d : ℕ+)
    {β x α z A B C ε : ℝ} {a n N j h : ℕ}

def halo (l : ℕ+) (σ L : ℝ) :=
  3 * (PairSum.constant l (σ/2) (PairSum.offset (2*σ) (σ/2) σ) 4 * L)

def scaled (v y t C : ℝ) :=
  let L := PairSum.rowFee s δ 1 w * y
  let T := halo l σ L
  let q := 8*v
  let r := d.val*(4*q)
  Rod.externalPrice (13*(q*(coefficient d*T*(3*(coefficient d*L)))))
    (2*(coefficient d*T)) (coefficient d*C)
    (q * (b*(copies d*(w*l.val))) + (r*(2*chargeUnit s δ 1 w*y*y) + r*(fixed s δ 1 w*y))) +
    3/2 * (C * (t*L))

set_option maxHeartbeats 800000 in
lemma fee_scaled (p : 0 < n) :
    fee a n d s δ w (β*l.val^n) β b σ C =
    scaled s δ w b σ d (a / (l.val:ℝ)^n) β⁻¹ (n / (l.val:ℝ)^n) C := by
  have e : ((l.val:ℝ)^n)⁻¹ * l.val = ((l.val:ℝ)^(n-1))⁻¹ := by
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ,_root_.mul_inv_rev,mul_comm (l.val:ℝ)⁻¹]
      simp
  have g : (l.val:ℝ)^n ≠ 0 := by positivity
  have t : 3*unitBound l (σ/2) (PairSum.offset (2*σ) (σ/2) σ) 4
      (PairSum.rowFee s δ (β*l.val^n) w) n = halo l σ (PairSum.rowFee s δ 1 w*β⁻¹) := by
    simp only [unitBound,halo,PairSum.rowFee,div_eq_mul_inv,_root_.mul_inv_rev,inv_one]
    field_simp
  have z : reduced l w (n-1) = w * (((l.val:ℝ)^n)⁻¹ * l.val) := by
    rw [e,reduced,div_eq_mul_inv]
  simp only [fee,exchangeError,t]
  simp only [scaled,balancedPrice,PairSum.last,z,Slot.totalBill,Slot.fixed,
    Slot.chargeUnit,PairSum.rowFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,_root_.mul_inv_rev,inv_one]
  congr 1
  · congr 1 <;> ring
  · ring

def residue (l : ℕ+) (v C : ℝ) :=
  Real.exp (coefficient d*C) * (Real.exp (8*v*(b*(copies d*(w*l.val))))-1) +
    (coefficient d*C)^3

lemma scaled_zero (v C : ℝ) : scaled s δ w b σ d v 0 0 C = residue w b d l v C := by
  simp [scaled,halo,Rod.externalPrice,Rod.priceTwo,residue]

#print axioms fee_scaled
#print axioms scaled_zero

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
