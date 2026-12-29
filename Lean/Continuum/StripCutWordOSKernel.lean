import StripCutWordJoint
/-! The reflected kernel on positive times is positive on arbitrary finite sets of word-time pairs. -/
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
structure Law where
  data : ℝ → Mixed.Table
  rate : ℝ
  reflect : Reflection data
  spectral : Spectral data rate

structure Point (A : Law) where
  label : ℕ
  time : ℝ
  pos : 0 < time

variable {A : Law}

def kernel (x y : Point A) := A.data (x.time + y.time) x.label y.label

lemma kernel_star (x y : Point A) : star (kernel y x) = kernel x y := by
  let u : ℕ → Point A := fun n => if n = 0 then x else y
  have p := A.reflect (fun i => (u i).label) (fun i => (u i).time) (fun i => (u i).pos)
  simpa [reflectedTable,u,kernel] using p.hermitian.apply 0 1

lemma enumerate (D : Finset (Point A)) :
    ∃ u : ℕ → Point A, ∀ f : Point A → ℂ, ∑ i ∈ range D.card, f (u i) = ∑ x ∈ D, f x := by
  let e := D.equivFin
  let u := fun n => if h : n < D.card then (e.symm ⟨n,h⟩).val else ⟨0,1,one_pos⟩
  refine ⟨u,fun f => ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [u,Fin.isLt,dif_pos]
  exact (Equiv.sum_comp e.symm (fun x => f x.val)).trans (D.sum_attach f)

lemma kernel_nonneg (D : Finset (Point A)) (f : Point A → ℂ) :
    0 ≤ ∑ x ∈ D, ∑ y ∈ D, star (f x) * f y * kernel x y := by
  obtain ⟨u,h⟩ := enumerate D
  have p := A.reflect (fun i => (u i).label) (fun i => (u i).time) (fun i => (u i).pos)
    (range D.card) (fun i => f (u i))
  rw [← h (fun x => ∑ y ∈ D, star (f x) * f y * kernel x y)]
  refine le_of_le_of_eq p (sum_congr rfl fun i _ => ?_)
  exact h (fun y => star (f (u i)) * f y * kernel (u i) y)

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
