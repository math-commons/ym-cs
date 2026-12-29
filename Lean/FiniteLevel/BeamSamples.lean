import BeamGrid
import BeamSum
/-!
# Applying a late test and an early drop to a joint limit on cubes
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {C : ∀ i, Channel (n i)}
variable {r K : ℝ} {μ : FiniteMeasure Band}

lemma Late.subseq {φ : ℕ → ℕ} (h : Late C d m r K) (q : StrictMono φ) :
    Late (n:=n ∘ φ) (fun i => C (φ i)) (d ∘ φ) (m ∘ φ) r K :=
  ⟨h.grows.comp q.tendsto_atTop,q.tendsto_atTop.eventually h.fits,
    q.tendsto_atTop.eventually h.test⟩

lemma Late.time (h : Late C d m r K) (u : Tendsto (fun i => a i * d i) atTop (𝓝 1))
    (j : ℕ) : Tendsto (fun i => a i * (slot (n i) (j*d i)).val) atTop (𝓝 (j:ℝ)) := by
  have v := u.mul_const (j:ℝ)
  rw [one_mul] at v
  refine v.congr' ?_
  filter_upwards [h.grows.eventually (eventually_ge_atTop j),h.fits] with i l b
  have w : j*d i ≤ n i := (Nat.mul_le_mul_right _ (l.trans (Nat.le_add_right _ _))).trans b
  rw [slot,Fin.val_mk,min_eq_right w,Nat.cast_mul]
  ring

variable {B : ∀ i, Cube (n i)} {φ : ℕ → ℕ} {ν : Label → FiniteMeasure Band} {y : Label}

theorem Joint.grid (z : Joint B a φ ν) (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (h : Late (n:=n) (fun i => (B i).pick y) d m r K) :
    OnGrid (n:=n ∘ φ) (fun i => (B (φ i)).pick y) (d ∘ φ) (ν y) := by
  intro j p
  exact z.at_date y j (by positivity) (fun i => slot _ (j*d (φ i)))
    ((h.time u j).comp z.increasing.tendsto_atTop)

theorem Joint.charged (z : Joint B a φ ν) (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (h : Late (n:=n) (fun i => (B i).pick y) d m r K) (q : 0 < r) (b : r < 1) :
    Cut (ν y) r :=
  (h.subseq z.increasing).cut (z.grid u h) q b

#print axioms Late.time
#print axioms Joint.grid
#print axioms Joint.charged

end Beam
end YMCS.Torus.WilsonLoop.Time
