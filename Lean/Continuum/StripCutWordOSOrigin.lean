import StripCutWordOSBoundary
/-! A canonical boundary vector for each word. Its nonnegative time translates are total and give the original table at all strictly positive times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}

def origin (A : Law) (i : ℕ) : Space A :=
  (cauchySeq_tendsto_of_complete (near_cauchy A i)).choose

lemma origin_limit (A : Law) (i : ℕ) :
    Tendsto (fun n => state (near A i n)) atTop (𝓝 (origin A i)) :=
  (cauchySeq_tendsto_of_complete (near_cauchy A i)).choose_spec

lemma at_time (s : ℝ≥0) (h : 0 < (s:ℝ)) (i : ℕ) :
    T s (origin A i) = state (A := A) ⟨i,s,h⟩ := by
  let x : Point A := ⟨i,s,h⟩
  let t : ℕ → ℝ≥0 := fun n => (⟨(near A i n).time,(near A i n).pos.le⟩ : ℝ≥0)
  have a : Tendsto t atTop (𝓝 0) := by
    exact NNReal.tendsto_coe.mp (near_zero A i)
  have u := ((strong (state x)).tendsto 0).comp a
  rw [T_zero] at u
  refine tendsto_nhds_unique (((T s).continuous.tendsto _).comp (origin_limit A i))
    (u.congr' (.of_forall fun n => ?_))
  simp only [Function.comp_apply,T_state,x,move,t,near,add_comm]
  rfl

theorem realize (A : Law) (i j : ℕ) (s : ℝ≥0) (p : 0 < (s:ℝ)) :
    ⟪origin A i,T s (origin A j)⟫_ℂ = A.data s i j := by
  have h : 0 < ((s/2 : ℝ≥0):ℝ) := by simp; exact p
  rw [← add_halves s,T_add,← T_symmetric,at_time _ h,at_time _ h,correlation]
  simp only [NNReal.coe_add]

theorem cyclic {P : Space A → Prop} (c : IsClosed {f | P f}) (z : P 0)
    (a : ∀ f g, P f → P g → P (f+g)) (m : ∀ (b : ℂ) f, P f → P (b • f))
    (h : ∀ i s, P (T s (origin A i))) (f : Space A) : P f := by
  refine total c z a m (fun x => ?_) f
  have u := h x.label ⟨x.time,x.pos.le⟩
  rw [at_time ⟨x.time,x.pos.le⟩ x.pos] at u
  exact u

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
