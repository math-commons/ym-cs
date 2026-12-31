import IntegratedHistory
import ParityCloverFlux
/-!
# Reading the common coordinates on only one orientation per plaquette
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical Matrix ContDiff RealInnerProductSpace
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Curvature.Block
open YMCS.AnalyticHistory.Powers (Face)
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.CloverTail.Moments
open Vacuum Vacuum.Slice ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Variation YMCS.Ward
open YMCS.Marked.XJ.Match.Compatible.Carry
variable {m : ℕ+}

abbrev Ix (m : ℕ+) := Face (cube m)
abbrev Dir (m : ℕ+) := Ix m → ℝ

def ordered (A : Fourier.Config m) : Dir m :=
  fun f => diff (Transport.links A) f

theorem ordered_eq (A : Fourier.Config m) (x : Point m) (i j c : Axis) :
    ordered A (((x,i),c),j) = curvature m A c x i j := by
  rfl

def orient (a : Dir m) (c : Axis) (x : Point m) (i j : Axis) : ℝ :=
  if i < j then a (((x,i),c),j)
  else if j < i then -a (((x,j),c),i) else 0

def readFlux (m : ℕ+) : Dir m →L[ℝ] Flux m :=
  LinearMap.toContinuousLinearMap {
    toFun := orient
    map_add' := by
      intro a b
      funext c x i j
      simp only [orient,Pi.add_apply]
      split_ifs <;> ring
    map_smul' := by
      intro s a
      funext c x i j
      simp only [orient,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
      split_ifs <;> ring }

theorem read_ordered (A : Fourier.Config m) : readFlux m (ordered A) = curvature m A := by
  funext c x i j
  change orient (ordered A) c x i j = _
  simp only [orient,ordered_eq]
  split_ifs with h k
  · rfl
  · change -Fourier.face (A c) x j i = Fourier.face (A c) x i j
    unfold Fourier.face
    abel
  · have e : i = j := le_antisymm (le_of_not_gt k) (le_of_not_gt h)
    subst j
    change 0 = Fourier.face (A c) x i i
    unfold Fourier.face
    abel

def basis {ι : Type} [DecidableEq ι] (i : ι) : ι → ℝ := Pi.single i 1

theorem basis_sum {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    ∑ i, a i • basis i = a := by
  funext i
  simp [basis,Finset.sum_apply,Pi.single_apply]

theorem unused (x : Point m) (i j c : Axis) (d : j ≤ i) :
    readFlux m (basis (((x,i),c),j)) = 0 := by
  funext b y k p
  change orient _ b y k p = 0
  unfold orient
  split_ifs with u v
  · exact Pi.single_eq_of_ne (by intro e; cases e; exact (not_lt.mpr d) u) _
  · rw [show basis (((x,i),c),j) (((y,p),b),k) = 0 from
      Pi.single_eq_of_ne (by intro e; cases e; exact (not_lt.mpr d) v) _, neg_zero]
  · rfl

#print axioms ordered_eq
#print axioms read_ordered
#print axioms unused

end YMCS.Torus.ParityClover.Grid.Cube
end
