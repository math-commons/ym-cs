import FreezePolar

/-!
# Every separated product has a limit along either sign of a coordinate
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Freeze
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

variable {n₀ s₀ : ι → ℕ} {Z₀ : ι → Fin m → ℂ}

variable {Q : ℕ → Fin 2 → Fin 2 → ℂ}

lemma back_inside (d : Axis) (r : ℕ) (x : Chart.Index) (i : Axis)
    (a : x d ≤ r) (b : i = d → x d < r) :
    endRow r r d x i d ≤ r ∧ (i = d → endRow r r d x i d < r) := by
  simp only [endRow,if_true]
  split <;> constructor
  · omega
  · intro e;have := b e;omega
  · omega
  exact fun e => by contradiction

lemma With.back (v : With d r f) : With d r (Freeze.back d r f) := by
  refine ⟨v.1.back d r,fun U V h => congrArg conj (v.2 _ _ ?_)⟩
  intro x i a b
  have y := back_inside d r x i a b
  simp only [endView,h _ _ y.1 y.2]

lemma back_twice (v : Local r d f) : back d r (back d r f) = f := by
  funext U
  simp only [back,starRingEnd_self_apply]
  apply v
  intro x i a b
  have z : endRow r r d (endRow r r d x i) i = x := by
    funext k
    by_cases e : k = d
    · subst k
      simp only [endRow,if_true]
      split
      · rename_i e
        have := b e
        omega
      omega
    simp [endRow,e]
  simp only [endView,z]
  split <;> simp_all only [inv_inv]

lemma enclose (v : Supported f) (w : Supported g) (d : Axis) :
    ∃ r, With d r f ∧ With d r g := by
  obtain ⟨a,y⟩ := v.loc
  obtain ⟨b,z⟩ := w.loc
  exact ⟨max a b,⟨v,(y d).widen (le_max_left a b)⟩,w,(z d).widen (le_max_right a b)⟩

theorem separate (h : Thermodynamic β l m₀ μ) (v : Supported f) (w : Supported g)
    (d : Axis) :
    ∃ z, Tendsto (fun s => law β l (push d s f * g)) atTop (𝓝 z) := by
  obtain ⟨r,a,b⟩ := enclose v w d
  obtain ⟨z,p⟩ := face_limit h a b.back
  have u : Tendsto (fun s : ℕ => s-(r+1)) atTop atTop := tendsto_atTop.2 fun j =>
    (eventually_ge_atTop (j+r+1)).mono fun _ _ => by omega
  refine ⟨z,(p.comp u).congr' ?_⟩
  filter_upwards [eventually_gt_atTop r] with i y
  simp only [Function.comp_apply,face,back_twice b.2,show r+(i-(r+1))+1=i by omega]

#print axioms back_inside
#print axioms With.back
#print axioms back_twice
#print axioms enclose
#print axioms separate

end YMCS.Marked.Corner.Freeze
