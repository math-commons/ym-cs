import FreezeForm

/-!
# The same thermal count controls reflected forms in every coordinate direction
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

lemma Supported.rename (h : Supported f) (P : Rigid.Order) : Supported (Corner.rename P f) := by
  obtain ⟨r,b⟩ := h.loc
  exact ⟨rename_cont h.cont P,r,rename_local b P⟩

lemma Charted.turn (h : Charted d r L₀) (P : Rigid.Order) :
    Charted (P d) r (fun i => rename P (L₀ i)) :=
  ⟨fun i => (h.1 i).rename P,fun i => (h.2 i).rename P⟩

lemma push_turn (P : Rigid.Order) (d : Axis) (s : ℕ) (f : Input → ℂ) :
    rename P (push d s f) = push (P d) s (rename P f) := by
  funext U
  refine congrArg f (funext fun z => congrArg U (Prod.ext (funext fun i => ?_) rfl))
  simp only [Function.comp_apply,row,Equiv.symm_apply_eq]

lemma back_turn (P : Rigid.Order) (d : Axis) (r : ℕ) (g : Input → ℂ) :
    rename P (back d r g) = back (P d) r (rename P g) := by
  funext U
  refine congrArg conj (congrArg g (funext fun z => ?_))
  have t : (endRow r r d z.1 z.2 ∘ P.symm) =
      endRow r r (P d) (z.1 ∘ P.symm) (P z.2) := by
    funext i
    simp [endRow,Equiv.symm_apply_eq]
  simp [endView,rewire,t]

lemma turn_table (β : ℝ) (l : ℕ) (y : Charted d r L₀) :
    table β l d r L₀ = table β l (cyc d) r (fun i => rename cyc (L₀ i)) := by
  funext s i k
  have h := face_cont (y.cont k) (y.cont i) d r s
  have e : rename cyc (face d r s (L₀ k) (L₀ i)) =
      face (cyc d) r s (rename cyc (L₀ k)) (rename cyc (L₀ i)) := by
    unfold face
    rw [← push_turn,← back_turn]
    rfl
  unfold table law
  exact congrArg (limUnder atTop) (funext fun t => (atBox_turn h β l t t t).trans
    (congrArg (fun f => atBox β l f t t t) e))

theorem in_time (β : ℝ) (l : ℕ) (y : Charted d r L₀) :
    ∃ Q, Charted 2 r Q ∧ table β l d r L₀ = table β l 2 r Q := by
  fin_cases d
  · exact ⟨_,(y.turn cyc).turn cyc,(turn_table β l y).trans (turn_table β l (y.turn cyc))⟩
  · exact ⟨_,y.turn cyc,turn_table β l y⟩
  exact ⟨_,y,rfl⟩

theorem forms (h : Thermodynamic β l m₀ μ) (y : Charted d r L₀) :
    Forms (table β l d r L₀) := by
  obtain ⟨Q,z,e⟩ := in_time β l y
  rw [e]
  exact time_forms h z

theorem bound (h : Thermodynamic β l m₀ μ) (y : Charted d r L₀)
    (b : Band β l k₀ q) (e : k₀^2 < m) : Bound (table β l d r L₀) q := by
  obtain ⟨Q,z,f⟩ := in_time β l y
  rw [f]
  exact time_bound h z b e

#print axioms Supported.rename
#print axioms Charted.turn
#print axioms push_turn
#print axioms back_turn
#print axioms turn_table
#print axioms in_time
#print axioms forms
#print axioms bound

end YMCS.Marked.Corner.Freeze
