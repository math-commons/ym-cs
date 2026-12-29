import CloverShellFeature
/-! Exchange a single tile with an independent Haar tile. The other coordinates stay fixed. -/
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

def put (i : Fin n) (W : Tiles n) (V : Tiles 1) : Tiles n :=
  fun e => if e.1.1 = i then V ((0,e.1.2),e.2) else W e

def exchange (i : Fin n) (z : Tiles n × Tiles 1) :=
  (put i z.1 z.2,restrictOne i z.1)

lemma put_same (i : Fin n) (W : Tiles n) (V : Tiles 1) :
    restrictOne i (put i W V) = V := by
  funext e
  have q : e.1.1 = 0 := Subsingleton.elim _ _
  rcases e with ⟨⟨j,y⟩,d⟩
  change j = 0 at q
  subst j
  simp [restrictOne,put]

lemma put_other {i j : Fin n} (a : j ≠ i) (W : Tiles n) (V : Tiles 1) :
    restrictOne j (put i W V) = restrictOne j W := by
  funext e
  simp [restrictOne,put,a]

lemma put_twice (i : Fin n) (W : Tiles n) (V : Tiles 1) :
    put i (put i W V) (restrictOne i W) = W := by
  funext e
  rcases e with ⟨⟨j,y⟩,d⟩
  by_cases t : j = i
  · subst j; simp [put,restrictOne]
  simp [put,t]

lemma put_cont (i : Fin n) : Continuous (fun z : Tiles n × Tiles 1 => put i z.1 z.2) := by
  apply continuous_pi
  intro e
  simp only [put]
  split <;> fun_prop

theorem exchange_law (i : Fin n) :
    MeasurePreserving (exchange i) ((white n).prod (white 1)) ((white n).prod (white 1)) := by
  letI (m : ℕ) : (white m).IsHaarMeasure := Measure.pi.isHaarMeasure _
  letI : ((white n).prod (white 1)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have t : Continuous (exchange i) := (put_cont i).prodMk ((restrict_cont i).comp continuous_fst)
  refine Bridge.preserve t ?_ ?_ ?_
  · apply Prod.ext
    · funext e; simp only [exchange,put]; split <;> rfl
    rfl
  · intro z w
    apply Prod.ext
    · funext e; simp only [exchange,put,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply]; split <;> rfl
    rfl
  intro z
  exact ⟨exchange i z,Prod.ext (put_twice i z.1 z.2) (put_same i z.1 z.2)⟩

end YMCS.Marked.Shell
end
