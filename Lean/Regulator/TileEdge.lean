import TileSpread
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}
open Schur.Estimate YMCS.TreeQuotient.Wave
variable {G : Field (fine k M)} {e : Site M × Axis} {w : Seeds k}
variable {U : Field M}


def increment (U : Field M) (G : Field (fine k M)) (e : Site M × Axis)
    (c : Axis) (w : Seeds k) := sinPart (U e) c - sinPart (oneSample G w e) c

structure EdgeControl (U : Field M) (G : Field (fine k M)) (e : Site M × Axis)
    (c : Axis) (a r : ℝ) : Prop where
  compare : ∀ w, PairBound c (U e) (oneSample G w e)
    (increment U G e c w) a (4*r)
  avg : |expectation (Seeds k) (increment U G e c) -
    sinPart (mismatch U G e) c| ≤ 4*a*r

lemma ample_large (k : ℕ+) (p : 0 ≤ a) : a ≤ ample k a := by
  apply le_mul_of_one_le_left p
  have e : (1:ℝ) ≤ k.val := by exact_mod_cast k.property
  linarith

theorem edge_control (h : ∀ e, op.d (G e) 1 ≤ a) (p : 0 ≤ a)
    (y : ∀ e, op.d (U e) 1 ≤ a) (f : ample k a ≤ 1/2)
    (u : 0 ≤ r) (q : Torus.near G (start k e.1) (16*k.val+2) r)
    (v : op.d (mismatch U G e) 1 ≤ r) (c : Axis) :
    EdgeControl U G e c (ample k a) (spread k*r) := by
  let A := Vacuum.predict k M G e
  let B := straight k M G e
  let Z := fun w => oneSample G w e
  have d : A.val = Prediction.choose (barycenter Z) B.val := rfl
  obtain ⟨s₁,s₂,s₃⟩ := normalized_mean Z d f (one_near h p e) (sample_spread q u) c
  have m : op.d (U e) A ≤ spread k*r := by
    rw [← op.right A⁻¹,mul_inv_cancel]
    exact v.trans (le_mul_of_one_le_left u (spread_unit k))
  constructor
  · intro w
    refine PairBound.exactly c ((y _).trans (ample_large _ p)) (one_near h p e w) ?_
    have w₀ : op.d B (Z w) ≤ spread k*r := (norm_sub_rev _ _).trans_le (sample_spread q u w)
    exact (op.triangle _ A _).trans ((add_le_add m
      ((op.triangle _ B _).trans (add_le_add s₂ w₀))).trans_eq (by ring))
  have b := (closing (U e) A c).trans
    (mul_le_mul m s₁ (d_pos ..) ((d_pos ..).trans m))
  have g : increment U G e c =
      (fun _ : Seeds k => sinPart (U e) c) - (fun i => sinPart (Z i) c) := rfl
  rw [g,map_sub,constant_mean]
  change |sinPart (U e) c - _ - sinPart (U e * A⁻¹) c| ≤ _
  have b₀ := abs_le.mp b
  have a₀ := abs_le.mp s₃
  rw [abs_le]
  constructor <;> linarith

end
end YMCS.Torus.Squares
