import LoopTimeReflection
import ScreenData
/-!
# Spatial Wilson insertions at each residue of the Euclidean time circle
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder

abbrev Stamp (N : Shape) := ZMod (N 2).val

def slice (t : Stamp N) (U : Field N) : Plane.Links N :=
  fun a => U (Plane.join a.1 t,a.2.castSucc)

lemma slice_cont (t : Stamp N) : Continuous (slice (N:=N) t) :=
  continuous_pi fun _ => continuous_apply _

def insertion (C : Spatial N) (t : Stamp N) : Layer N 2 where
  atSite := Plane.join 0 t
  fn U := C.eval (slice t U)
  cont := C.cont.comp (slice_cont t)
  bound U := C.bound _
  depends U V h := by
    apply congrArg C.eval
    funext a
    exact h _ _ rfl ((by decide : ∀ j : Fin 2, j.castSucc ≠ 2) a.2)

lemma insertion_zero (C : Spatial N) (U : Field N) : (insertion C 0).fn U = C.value U := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (N 2).pos.ne'
  have a : Plane.clock e 0 = 0 := (ZMod.val_injective _)
    ((Plane.clock_val e 0).trans ZMod.val_zero.symm)
  rw [← C.actual e,← a]
  rfl

lemma insertion_real (C : Spatial N) (t : Stamp N) (U : Field N) :
    conj ((insertion C t).fn U) = (insertion C t).fn U :=
  C.real _

def shiftBy (s : Stamp N) : Field N → Field N :=
  Rigid.slide (Plane.join 0 s)

lemma slice_shift (t s : Stamp N) (U : Field N) :
    slice t (shiftBy s U) = slice (t+s) U := by
  funext a
  apply congrArg (fun y => U (y,a.2.castSucc))
  change Plane.join a.1 t + Plane.join 0 s = Plane.join a.1 (t+s)
  funext i
  fin_cases i <;> simp [Plane.join]

lemma shifted_value (C : Spatial N) (t s : Stamp N) (U : Field N) :
    (insertion C t).fn (shiftBy s U) = (insertion C (t+s)).fn U :=
  congrArg C.eval (slice_shift t s U)

lemma insertion_gauge (C : Spatial N) (t : Stamp N) (g : Frames N) (U : Field N) :
    (insertion C t).fn (rotate g U) = (insertion C t).fn U := by
  have e (W : Field N) : (insertion C t).fn W = C.value (shiftBy t W) := by
    rw [← insertion_zero,shifted_value,zero_add]
  have h : shiftBy t (rotate g U) =
      rotate (g ∘ Rigid.addr (Plane.join 0 t)) (shiftBy t U) := by
    funext a
    simp [shiftBy,Rigid.slide,rotate,Rigid.addr_step]
  rw [e,h,C.gauge,← e]

lemma invariant_density (β : ℝ) (k : ℤ) (v : Site N) (U : Field N) :
    density β k (Rigid.slide v U) = density β k U := by
  have e : Torus.gauge β (Rigid.slide v U) = Torus.gauge β U :=
    tendsto_nhds_unique (Forest.Coupling.polynomial_limit β _)
      ((Forest.Coupling.polynomial_limit β U).congr fun j => (Rigid.slide_poly v β j U).symm)
  rw [density,density,e,Rigid.slide_det]

lemma stationary (β : ℝ) (k : ℤ) (s : Stamp N) {F : Field N → ℂ} (h : Continuous F) :
    expectation β k (fun U => F (shiftBy s U)) = expectation β k F := by
  have a : Integrable (fun U => density β k U * F U) (prior N) := ((density_continuous β k).mul h).integrable_of_hasCompactSupport
    (μ:=prior N) (.of_compactSpace _)
  unfold expectation
  rw [← Momentum.rearranged (Rigid.slide_law (Plane.join 0 s)) a]
  simp only [invariant_density,shiftBy]

#print axioms slice_cont
#print axioms insertion_zero
#print axioms insertion_real
#print axioms slice_shift
#print axioms shifted_value
#print axioms insertion_gauge
#print axioms invariant_density
#print axioms stationary

end YMCS.Torus.WilsonLoop.Time
