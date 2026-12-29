import CloverShellBare
/-! Translation invariance converts the extensive energy bound to the cost of the twelve clover leaves at any one mark. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}

def localHeat (x : Site N) (U : Field N) := ∑ i, plaquettes (blades U x i)

lemma local_nn (x : Site N) (U : Field N) : 0 ≤ localHeat x U :=
  sum_nonneg fun _ _ => plaq_nn _

lemma local_cont (x : Site N) : Continuous (localHeat x) := by
  have v := Complex.continuous_re.comp (cell_cont x)
  have e : localHeat x = fun U => -(cell x U).re := by
    funext U
    simp [Replicas.cell,localHeat]
  rw [e]
  exact v.neg

lemma slide_heat (v x : Site N) (U : Field N) :
    localHeat x (slide v U) = localHeat (addr v x) U := by
  simp only [localHeat,blades,plaquettes,leaf,face_slide,path_slide,addr_back]

def Stationary (w : Field N → ℝ) := ∀ v U, w (slide v U) = w U

lemma local_stationary (b : Continuous w) (h : Stationary w) (x y : Site N) :
    avg w (localHeat x) = avg w (localHeat y) := by
  have e : addr (y-x) x = y := by change x+(y-x)=y; abel
  let m := slide_law (y-x)
  have c : Continuous (fun U => w U / mass N w * localHeat x U) :=
    (b.div_const _).mul (local_cont x)
  have a : AEStronglyMeasurable (fun U => w U / mass N w * localHeat x U)
      (Measure.map (slide (y-x)) (prior N)) := c.aestronglyMeasurable
  unfold avg
  conv_lhs => rw [← m.map_eq,integral_map m.measurable.aemeasurable a]
  simp only [h _ _,slide_heat,e]

theorem extensive (b : Continuous w) (h : Stationary w) (x : Site N) :
    avg w energy = Forest.count N * avg w (localHeat x) := by
  have c (y : Site N) (_ : y ∈ univ) :
      Integrable (fun U => w U / mass N w * localHeat y U) (prior N) :=
    int_real ((b.div_const _).mul (local_cont y))
  have e : avg w energy = ∑ y : Site N, avg w (localHeat y) := by
    unfold avg
    rw [← integral_finsetSum _ c]
    simp only [← Finset.mul_sum,localHeat,sum_plaquettes]
  rw [e]
  simp only [local_stationary b h _ x,sum_const,card_univ,nsmul_eq_mul,Forest.count]

end YMCS.Marked.Shell
end
