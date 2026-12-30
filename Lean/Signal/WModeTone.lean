import WilsonSpaceLossPeriod
import Mathlib.Analysis.Fourier.AddCircleMulti
/-! Fixed integer frequencies restricted to each finite spatial torus. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

abbrev Index := Fin 2 → ℤ

def wave (m : Index) : C(Area,ℂ) :=
  ⟨fun x => fourier (m 0) x.1 * fourier (m 1) x.2,by fun_prop⟩

lemma wave_add (m : Index) (x y : Area) : wave m (x+y) = wave m x * wave m y := by
  simp only [wave,ContinuousMap.coe_mk,Prod.fst_add,Prod.snd_add,fourier_apply,
    smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  ring

lemma wave_norm (m : Index) (x : Area) : ‖wave m x‖ = 1 := by
  simp only [wave,ContinuousMap.coe_mk,norm_mul,fourier_apply,Circle.norm_coe,one_mul]

def window (m : Index) : Window :=
  ⟨wave m,(ContinuousMap.norm_le _ zero_le_one).mpr fun x => (wave_norm m x).le⟩

def character (N : Shape) (m : Index) : AddChar (Plane.Base N) ℂ :=
  ⟨fun x => wave m (chart N x),by simp [wave],
    fun x y => by rw [map_add,wave_add]⟩

lemma restriction (m : Index) : sample N (window m) = frequency (character N m) := rfl

def half : Area := (((1/2:ℝ):UnitAddCircle),0)

lemma half_period : half+half = 0 := by
  ext
  · change ((↑(1/2:ℝ):UnitAddCircle)+↑(1/2:ℝ)) = 0
    rw [← QuotientAddGroup.mk_add,show (1:ℝ)/2+1/2=1 by norm_num]
    exact AddCircle.coe_period _
  · exact zero_add _

lemma wave_even {m : Index} (e : Even (m 0)) : wave m half = 1 := by
  obtain ⟨l,h⟩ := e
  have a : (m 0) • half.1 = 0 := by
    rw [h,add_smul,← smul_add,← Prod.fst_add,half_period,Prod.fst_zero,smul_zero]
  change fourier (m 0) half.1 * fourier (m 1) (0:UnitAddCircle) = 1
  rw [fourier_apply,a,fourier_eval_zero,mul_one]
  exact fourier_zero'

#print axioms wave_even
#print axioms character

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
