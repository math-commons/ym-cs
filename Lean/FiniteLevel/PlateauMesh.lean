import PlateauPhysical
/-!
# One dyadic mesh and its common reference subtraction on every integral shape
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
open FiveBox FiveBox.CapSignal
variable {l : ℕ} {P : Period → ℝ} {A : Schedule}
variable {a b c : ℕ}

lemma size_eq (A : Schedule) (i : 0 < a) (h : 0 < b) (u : 0 < c) (j : ℕ) :
    lengths (A.mesh j (a,b,c)) = ObservationGrid.cell (a*A.R) (b*A.R) (c*A.R) := by
  funext v
  fin_cases v
  · exact A.side_length j h
  · exact A.side_length j u
  exact A.side_length j i

lemma ratio_eq (A : Schedule) (i : 0 < a) (h : 0 < b) (u : 0 < c) (j : ℕ) :
    volumeRatio (A.mesh j (a,b,c)) = (a:ℝ)*b*c := by
  rw [volumeRatio,size_eq A i h u,Fin.prod_univ_three]
  change ((b:ℝ)*A.R)*((c:ℝ)*A.R)*((a:ℝ)*A.R)/(A.spacing j*A.count j)^3 = _
  rw [A.spacing_exact]
  have v := A.pos
  field_simp

def priced (A : Schedule) (l j : ℕ) : Logs := fun s => Five.readLog 1 l (A.mesh j s)

def common (A : Schedule) (l j : ℕ) := referenceLog 1 l (A.mesh j (1,1,1))

lemma cancel (A : Schedule) (l j : ℕ) (i : 0 < a) (h : 0 < b) (u : 0 < c) :
    priced A l j (a,b,c) = A.logs l j (a,b,c) - (a:ℝ)*b*c*common A l j := by
  rw [priced,Five.readLog,subtract_log (positive_trace l) one_pos,Complex.ofReal_re,
    Real.log_exp,ratio_eq A i h u]
  rfl

lemma mesh_limit (A : Schedule) (i : 0 < a) (h : 0 < b) (u : 0 < c) :
    Tendsto (fun j => A.mesh j (a,b,c)) atTop
      (approach thermalNode (ObservationGrid.cell (a*A.R) (b*A.R) (c*A.R))) := by
  apply tendsto_comap_iff.mpr
  have v : Tendsto (fun j => lengths (A.mesh j (a,b,c))) atTop
      (𝓝 (ObservationGrid.cell (a*A.R) (b*A.R) (c*A.R))) := by
    simp_rw [size_eq A i h u]
    exact tendsto_const_nhds
  exact A.spacing_zero.prodMk_nhds v

theorem priced_limit (A : Schedule) (p : Candidate 1 l P)
    (i : 0 < a) (h : 0 < b) (u : 0 < c) :
    Tendsto (fun j => priced A l j (a,b,c)) atTop
      (𝓝 (Five.box (relative P A.R) A.R a b c)) := by
  have g := A.pos
  exact mesh_log one_pos p g (cell_live (by positivity) (by positivity) (by positivity))
    (mesh_limit A i h u)

#print axioms size_eq
#print axioms ratio_eq
#print axioms cancel
#print axioms mesh_limit
#print axioms priced_limit
end YMCS.Marked.FiniteLevel.Plateau
