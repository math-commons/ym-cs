import FreezeAxes

/-!
# Convergence of every off-diagonal entry by real polarization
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

def unpack (a b c d : ℝ) : ℂ := ↑((a-c-d)/2) + ↑((b-c-d)/2) * Complex.I

lemma unpack_cont : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => unpack x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold unpack
  fun_prop

lemma unpack_eq (A : Fin 2 → Fin 2 → ℂ) (e : conj (A 0 1) = A 1 0) :
    unpack (quad A ![1,1]) (quad A ![1,Complex.I]) (quad A ![1,0]) (quad A ![0,1]) =
      A 0 1 := by
  apply Complex.ext <;> simp [unpack,quad,Fin.sum_univ_two,← e,Complex.mul_re] <;> ring

lemma Forms.converges (h : Forms Q) :
    ∃ z, Tendsto (fun s => Q s 0 1) atTop (𝓝 z) := by
  have u (c : Fin 2 → ℂ) := tendsto_atTop_ciInf (h.dec c)
    (show BddBelow (Set.range (fun j => quad (Q j) c)) from
      ⟨0,by rintro _ ⟨j,rfl⟩;exact h.nn j c⟩)
  have v := (u ![1,1]).prodMk_nhds ((u ![1,Complex.I]).prodMk_nhds
    ((u ![1,0]).prodMk_nhds (u ![0,1])))
  exact ⟨_,(unpack_cont.continuousAt.tendsto.comp v).congr fun j =>
    unpack_eq (Q j) (h.symm j 0 1)⟩

def With (d : Axis) (r : ℕ) (f : Input → ℂ) := Supported f ∧ Local r d f

lemma two (a : With d r f) (b : With d r g) : Charted d r ![g,f] := by
  constructor
  · intro i
    fin_cases i
    · exact b.1
    exact a.1
  intro i
  fin_cases i
  · exact b.2
  exact a.2

lemma face_limit (h : Thermodynamic β l m₀ μ) (a : With d r f) (b : With d r g) :
    ∃ z, Tendsto (fun s => law β l (face d r s f g)) atTop (𝓝 z) :=
  (forms h (two a b)).converges

#print axioms unpack_cont
#print axioms unpack_eq
#print axioms Forms.converges
#print axioms two
#print axioms face_limit

end YMCS.Marked.Corner.Freeze
