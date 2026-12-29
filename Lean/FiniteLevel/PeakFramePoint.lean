import PeakFramePaths
/-!
# The force and the left sine transform at exactly the same site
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
lemma gauge_current (γ : Frames M) (U : Field M) (paths : Axis → List (Tap Axis)) (i : Axis) :
    current (rotate γ U) 1 (fieldResponse paths (rotate γ U)) i =
      gaugeVec γ (current U 1 (fieldResponse paths U) i) := by
  change Shift.curl 1 _ _ (i+1) (i+2) = gaugeVec γ (Shift.curl 1 _ _ (i+1) (i+2))
  simp only [Shift.curl,backwards,Shift.D,inv_one,one_smul,gauge_response,gauge_back,map_sub]

lemma gauge_spin (γ : Frames M) (U W : Field M) (i : Axis) (x : Site M) :
    spin (rotate γ U) (rotate γ W) i x = Colour.adjoint (γ x) (spin U W i x) := by
  have e : changeLink (rotate γ U) (rotate γ W) i x =
      γ x * changeLink U W i x * (γ x)⁻¹ := by
    unfold changeLink rotate
    group
  rw [spin,e,sine_turn,spin]

theorem bill_rotate (γ : Frames M) (U W : Field M) (paths : Axis → List (Tap Axis))
    (e : Site M × Axis) : billAt paths (rotate γ U) (rotate γ W) e = billAt paths U W e := by
  rw [billAt,billAt,gauge_current,gaugeVec_at,gauge_spin,LinearIsometryEquiv.inner_map_map]

theorem AtEdge.rotate_all (p : AtEdge U Y₀ W e d) (γ : Frames M) :
    AtEdge (rotate γ U) (rotate γ Y₀) (rotate γ W) e d := by
  refine ⟨fun f => (Slice.frame_d _ _ _ _).trans_le (p.before f),
    fun f => (Slice.frame_d _ _ _ _).trans_le (p.after f),?_,?_⟩
  · rw [rotate,rotate,p.fresh]
  intro f hf
  rw [rotate,rotate,p.same _ hf]

#print axioms bill_rotate
#print axioms AtEdge.rotate_all

end YMCS.Peak.Lattice
