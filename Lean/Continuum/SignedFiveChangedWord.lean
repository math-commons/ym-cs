import SignedFiveCoreShift
/-! Conversion back to the actual clover operator in a nearby signed law. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

def HomDiv (J : (Field N → ℂ) → ℂ) := ∀ F z, J (fun U => F U / z) = J F / z

def changedCenter (β : ℝ) (J : (Field N → ℂ) → ℂ) (x : Fin n → Site N) (p : Fin n → Label) :=
  fun j => J (fieldAt x β p j)

def changedIntrinsic (β : ℝ) (J : (Field N → ℂ) → ℂ) (x : Fin n → Site N) (p : Fin n → Label) :=
  J (shifted β p x (changedCenter β J x p))

lemma changed_array (x : Fin n → Site N) (β : ℝ) (C : ℝ) (a : HomDiv J) (p : Fin n → Label) :
    J (scatter x (rebase C (basis N β p) (changedMean J x (basis N β p)))) =
      changedIntrinsic β J x p / (markScale C β : ℂ)^n := by
  have y : changedMean J x (basis N β p) =
      fun j => changedCenter β J x p j / (β:ℂ) := by
    funext j
    rw [changedMean,at_one,a _ _]
    rfl
  rw [y,scaled_array,a _ _]
  rfl

lemma Nearby.clovers (q : Nearby β k x J C u) (b : 1 ≤ C) (d : u ≤ 1)
    (a : HomDiv J) (h : Wide N) (g : 0 < β) (p : Fin n → Label) :
    ‖changedIntrinsic β J x p -
      expectation β k (shifted β p x (fun j => target β k (p j) (x j)))‖ ≤
        ((n:ℝ)+1)*u*(markScale C β)^n := by
  have y := q.centered (A:=basis N β p) b d (fun j => palm_box h g _)
  have l : 0 < markScale C β := mul_pos g (by linarith)
  rw [changed_array _ _ _ a,old_array,← sub_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg l.le,div_le_iff₀ (pow_pos l n)] at y
  exact y

end YMCS.Marked.Shell.LocalPhase
end
