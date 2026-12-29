import CloverShellTile
/-! Insert a common Haar field into arbitrary moving windows without changing the regulator prior. -/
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

def white (n : ℕ) : Measure (Tiles n) := Measure.pi fun _ => haar

instance (n : ℕ) : IsProbabilityMeasure (white n) := by unfold white; infer_instance

def paste (c : Fin n → Site N) (W : Tiles n) (U : Field N) : Field N :=
  fun e => if d : e.1 ∈ Set.range (atlas c) then W (d.choose,e.2) else U e

lemma paste_inside (h : Fits c) (W : Tiles n) (U : Field N) (p : Fin n × Tile) (i : Axis) :
    paste c W U (atlas c p,i) = W (p,i) := by
  have t := Set.mem_range_self (f:=atlas c) p
  simp only [paste,dif_pos t,h t.choose_spec]

lemma paste_cont (c : Fin n → Site N) :
    Continuous (fun z : Tiles n × Field N => paste c z.1 z.2) := by
  apply continuous_pi
  intro e
  simp only [paste]
  split <;> fun_prop

theorem paste_law (c : Fin n → Site N) :
    MeasurePreserving (fun z : Tiles n × Field N => paste c z.1 z.2)
      ((white n).prod (prior N)) (prior N) := by
  letI : (white n).IsHaarMeasure := Measure.pi.isHaarMeasure _
  letI : (prior N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  letI : ((white n).prod (prior N)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  refine Bridge.preserve (paste_cont c) ?_ ?_ ?_
  · funext e
    simp only [paste]
    split <;> rfl
  · intro z w
    funext e
    simp only [paste,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply]
    split <;> rfl
  intro U
  refine ⟨(fun e => U (atlas c e.1,e.2),U),?_⟩
  funext e
  simp only [paste]
  split
  · next d => rw [d.choose_spec]
  rfl

end YMCS.Marked.Shell
end
