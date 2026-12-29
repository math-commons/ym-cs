import MarkedMesh

/-!
# The joint inequality survives the continuum limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]

lemma cut_time (q : 0 < n) (p : 0 < u) :
    Stress.tracks Mesh.a BoxControl.fine
      (fun w => LengthChange.side (innerCut n w) (outer n u w)) (length n+u) := by
  unfold Stress.tracks
  exact (tag_limit q p).congr fun w => by rw [outer_eq];rfl

theorem exterior_kernel (f : Replicas.Profile l Z₀) (A B : Beam) (h : Fits P n) (q : 0 < n)
    (g : Clear (pair P P) (cell (length n) A.size B.size))
    (z : ℝ) (u : ι → ℝ) (p : ∀ i, 0 < u i)
    (e : ∀ i, Clear P (cell (length n+u i) A.size B.size)) (x : ι → ℂ) :
    ‖∑ i, x i * traceAt Z₀ A.size B.size z (length n+u i) *
      torus l A.size B.size P (length n+u i)‖^2 ≤
    rp l A.size B.size P (length n) * traceAt Z₀ A.size B.size z (length n) *
      (∑ i, ∑ k, conj (x i)*x k * traceAt Z₀ A.size B.size z (length n+u i+u k)).re := by
  haveI := BoxControl.fine_live
  have t := BoxControl.positive q
  have a := panel_limit (R:=innerCut n) (S:=innerCut n) f A B z t (BoxControl.count_limit q)
  have b (i) := panel_limit (R:=innerCut n) (S:=outer n (u i)) f A B z
    (add_pos t (p i)) (cut_time q (p i))
  have c (i k) := panel_limit (R:=outer n (u i)) (S:=outer n (u k)) f A B z
    (add_pos (add_pos t (p i)) (p k)) (mixed_time q (p i) (p k))
  exact le_of_tendsto_of_tendsto
    ((tendsto_finsetSum univ fun i _ =>
      ((b i).ofReal.const_mul (x i)).mul (raw_limit A B (longer q (p i)) l P (e i))).norm.pow 2)
    (((norm_limit A B (arm q) l P g).mul a).mul ((Complex.continuous_re.tendsto _).comp
      (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun k _ =>
        (c i k).ofReal.const_mul (conj (x i)*x k))))
    (h.weighted q A B l z u p x)

#print axioms cut_time
#print axioms exterior_kernel

end YMCS.Marked.InfiniteBox.Cylinder
