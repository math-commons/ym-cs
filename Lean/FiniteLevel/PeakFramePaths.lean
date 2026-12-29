import PeakFrameDirect
/-!
# Gauge covariance of parallel-transported correction lists
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
theorem gauge_along (γ : Frames M) (U : Field M) (p : List (Axis × Bool)) (v : Lattice.Uniform M) :
    along (direct (rotate γ U)) p (gaugeVec γ v) = gaugeVec γ (along (direct U) p v) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨i,b⟩ := t
    cases b
    · change direct (rotate γ U) i (along _ p _) = gaugeVec γ (direct U i (along _ p _))
      rw [ih,gauge_direct]
    change (direct (rotate γ U) i).symm (along _ p _) =
      gaugeVec γ ((direct U i).symm (along _ p _))
    rw [ih,gauge_back]

lemma gauge_list (γ : Frames M) (U : Field M) (p : List (Tap Axis)) (F : Axis → Uniform M) :
    correction (direct (rotate γ U)) (fun i => gaugeVec γ (F i)) p =
      gaugeVec γ (correction (direct U) F p) := by
  unfold correction
  rw [map_list_sum]
  simp only [List.map_map,Function.comp_def,map_smul,map_sub,gauge_along]

lemma gauge_raw (γ : Frames M) (U : Field M) (i : Axis) :
    raw (rotate γ U) i = gaugeVec γ (raw U i) := by
  funext x
  rw [raw_at,gaugeVec_at,raw_at,face_rotated,sine_turn]

theorem gauge_response (γ : Frames M) (U : Field M) (paths : Axis → List (Tap Axis)) (i : Axis) :
    fieldResponse paths (rotate γ U) i = gaugeVec γ (fieldResponse paths U i) := by
  have e : raw (rotate γ U) = fun j => gaugeVec γ (raw U j) := funext (gauge_raw γ U)
  rw [fieldResponse,fieldResponse,liftKernel,liftKernel,e,gauge_list,map_add]

#print axioms gauge_along
#print axioms gauge_response

end YMCS.Peak.Lattice
