import CloverShellZero
/-! Exact plans suffice through their action alone. The zero-mass construction supplies a feasible plan even at level zero. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}

structure Joins (P D : Tiles n → ℂ) (K : Plan n) : Prop where
  cont : Continuous K
  left : source K = P
  right : dest K = D

lemma basic_joins {D : Tiles n → ℂ} (b : Continuous P) (d : Continuous D)
    (u : neutral P) (v : neutral D) : Joins P D (basic P D) :=
  ⟨basic_cont b d,basic_source _ d v,basic_dest _ b u⟩

lemma first_joins (k : ℤ) (r t : Mesh 1) : Joins (firstLaw k r) (firstLaw k t)
    (basic (firstLaw k r) (firstLaw k t)) :=
  basic_joins (first_cont _ _) (first_cont _ _) (neutral_first _ _) (neutral_first _ _)

lemma nth_joins (u : 2 ≤ n) (k : ℤ) (o y : Observation 1 n) : Joins (nthLaw k o) (nthLaw k y)
    (basic (nthLaw k o) (nthLaw k y)) :=
  basic_joins (nth_cont _ _) (nth_cont _ _) (neutral_nth u _ _) (neutral_nth u _ _)

lemma exact_price {D : Tiles n → ℂ} {K : Plan n} (v : Joins P D K)
    (e : Tiles n → ℝ) (Q : Tiles n → ℂ) :
    priceMove e P D K Q = action K Q := by
  simp [priceMove,v.left,v.right,cost]

end YMCS.Marked.Shell
end
