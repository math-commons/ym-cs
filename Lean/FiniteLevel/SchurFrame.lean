import SchurGround
/-!
# A Gaussian comparison on each Schur grid including the harmonic variables
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A : YMCS.Torus.Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
variable (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))
open MeasureTheory ProbabilityTheory
variable {D : Schur.Cov M}

structure Frame (τ : ℝ) (M : Shape) (β : ℝ) (C : Schur.Cov M) extends NoiseMap M β C where
  orbit : Schur.Orbit τ M β C
  balance : Balanced τ β map

namespace Frame

local instance frameMeasure {N : Shape} {b : ℝ} {d : Schur.Cov N} (s : Frame τ N b d) :
    MeasurableSpace s.space := borel _

local instance frameBorel {N : Shape} {b : ℝ} {d : Schur.Cov N} (s : Frame τ N b d) :
    BorelSpace s.space := ⟨rfl⟩

def stop (ht : 0 < τ) (r : Schur.Orbit τ M β D) : Frame τ M β D where
  space := Terminal β D
  map := anchored β D
  exactness := anchored_ladder (Schur.history (r.history ht)).2.1
  orbit := r
  balance := by
    intro z c i
    change β * (mean (ground M (terminal β D z)) c i)^2 ≤ 2 * τ * ‖z‖^2
    rw [mean_ground,sq,zero_mul,mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) ht.le) (sq_nonneg _)

variable (l3 : 3 ≤ l.val) (s : Frame τ M (β/l.val) (Schur.step l M τ C))

def extend (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1)) (l3 : 3 ≤ l.val)
    (s : Frame τ M (β/l.val) (Schur.step l M τ C)) : Frame τ (fine l M) β C where
  space := WithLp 2 (s.space × Space2 l M)
  map := combine B W s.map
  exactness := Block.extend B old ht W s.map s.exactness
  orbit := (Slice.data old).1
  balance := balanced_step B old ht W s.exactness.readout l3 s.balance

def avg {N : Shape} {b : ℝ} {d : Schur.Cov N} (u : Frame τ N b d)
    (F : Fields N → ℂ) := ∫ z, F (u.map z) ∂stdGaussian u.space

theorem disintegrate {F : Fields (fine l M) → ℂ} (f : Continuous F)
    (i : Integrable (fun z => F ((extend B old ht W l3 s).map z))
       (stdGaussian (extend B old ht W l3 s).space)) :
    (extend B old ht W l3 s).avg F = s.avg (Route.kernel B W F) := by
  letI : MeasurableSpace (Space2 l M) := borel _
  letI : BorelSpace (Space2 l M) := ⟨rfl⟩
  letI : MeasurableSpace (WithLp 2 (s.space × Space2 l M)) := borel _
  letI : BorelSpace (WithLp 2 (s.space × Space2 l M)) := ⟨rfl⟩
  exact integrate_high (E:=s.space) (G:=Space2 l M)
    (f.comp (combine B W s.map).continuous) i

end Frame

#print axioms Frame.stop
#print axioms Frame.extend
#print axioms Frame.avg
#print axioms Frame.disintegrate

end YMCS.Curvature.Block
