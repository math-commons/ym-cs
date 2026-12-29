import FreezeShift

/-!
# The infinite lattice pairing on local differences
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

def pair (β : ℝ) (l : ℕ) (d : Axis) (r s : ℕ) (f g : Input → ℂ) :=
  law β l (face d r s f g)

lemma Supported.sub (a : Supported f) (b : Supported g) : Supported (f-g) := by
  obtain ⟨t,y⟩ := a.loc
  obtain ⟨u,z⟩ := b.loc
  refine ⟨a.cont.sub b.cont,max t u,fun d U V p => ?_⟩
  exact congrArg₂ (· - ·) ((y d).widen (le_max_left t u) U V p)
    ((z d).widen (le_max_right t u) U V p)

lemma With.sub (a : With d r f) (b : With d r g) : With d r (f-g) :=
  ⟨a.1.sub b.1,fun U V p => congrArg₂ (· - ·) (a.2 U V p) (b.2 U V p)⟩

lemma law_sub (h : Thermodynamic β l m₀ μ) (v : Supported f) (w : Supported g) :
    law β l (f-g) = law β l f - law β l g := by
  refine tendsto_nhds_unique ((v.sub w).converges h cubes)
    (((v.converges h cubes).sub (w.converges h cubes)).congr fun j => ?_)
  let N := dim j j j
  have y (f : Input → ℂ) (p : Continuous f) :
      Integrable (fun U : Field N => density β l U * f (input U)) (prior N) :=
    ((density_continuous β (l:ℤ)).mul (p.comp input_cont)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [atBox,id_eq,signed,expectation,Function.comp_apply,Pi.sub_apply,mul_sub]
  erw [integral_sub (y f v.cont) (y g w.cont),sub_div]
  rfl

variable {f₁ : Input → ℂ}

lemma pair_sub (h : Thermodynamic β l m₀ μ) (v : Supported f) (w : Supported g)
    (y : Supported f₁) (d : Axis) (r s : ℕ) :
    pair β l d r s (f-g) f₁ = pair β l d r s f f₁ - pair β l d r s g f₁ := by
  unfold pair
  rw [← law_sub h (v.face y _ _ _) (w.face y _ _ _)]
  exact congrArg (law β l) (funext fun U => by simp [face,push,sub_mul])

lemma pair_sub_right (h : Thermodynamic β l m₀ μ) (v : Supported f) (w : Supported g)
    (y : Supported f₁) (d : Axis) (r s : ℕ) :
    pair β l d r s f₁ (f-g) = pair β l d r s f₁ f - pair β l d r s f₁ g := by
  unfold pair
  rw [← law_sub h (y.face v _ _ _) (y.face w _ _ _)]
  exact congrArg (law β l) (funext fun U => by simp [face,back,mul_sub])

lemma pair_shift (v : Supported f) (w : Supported g) (z : e ≠ d) (β : ℝ) (l r s t : ℕ) :
    pair β l d r s (push e t f) (push e t g) = pair β l d r s f g := by
  unfold pair face
  rw [push_back z,push_other z]
  exact law_shift (v.face w d r s).cont β l e t

#print axioms Supported.sub
#print axioms With.sub
#print axioms law_sub
#print axioms pair_sub
#print axioms pair_sub_right
#print axioms pair_shift

end YMCS.Marked.Corner.Freeze
