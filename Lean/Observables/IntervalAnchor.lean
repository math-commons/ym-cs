import IntervalConvergence

/-!
# Moving a product between a common cube reference and the transfer slab
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ}

variable {n : ℕ} {X Y : Samples n} {ρ b : ℝ}
variable {P : Fin n → Label} {S : Finset (Fin n)} {x y : Marks w n}
variable {A : ℝ → ℕ+} {L : Period}


def baseWord (k : ℤ) (A : ℝ → ℕ+) (P : Fin n → Label) (S : Finset (Fin n))
    (o : Observation 1 n) :=
  basedWord (beta 1 o.grid.a) k (Torus.cube (A o.grid.a)) S o.node (localList o.grid P)

def Known (k : ℤ) (A : ℝ → ℕ+) (X : Samples n) :=
  ∀ (P : Fin n → Label) (S : Finset (Fin n)), ∃ z,
    Tendsto (baseWord k A P S) (approach fieldNode X) (𝓝 z)

def offset (k : ℤ) (A : ℝ → ℕ+) (o : Mesh 1) (p : Label) :=
  let β := beta 1 o.a
  let J := LeafTest.curvature o.a β p
  J.mean β k o.sides - J.mean β k (Torus.cube (A o.a))

lemma base_single (k : ℤ) (A : ℝ → ℕ+) (P : Fin n → Label)
    (o : Observation 1 n) (i : Fin n) :
    baseWord k A P {i} o = offset k A o.grid (P i) := by
  simp only [baseWord,basedWord,moment,prod_singleton]
  let J := localList o.grid P i
  unfold LeafTest.based
  rw [← lin_sub _ _ (J.cont _) continuous_const,normalized (beta_pos _).le,
    J.mean_uniform _ _ _ (pivot o.grid.sides)]
  rfl

lemma Known.offset_limit (a : Known k A (L, (0:Locations 1))) (h : L ∈ sizes)
    (v : Tendsto w H (approach thermalNode L)) (p : Label) :
    ∃ z, Tendsto (fun u => offset k A (w u) p) H (𝓝 z) := by
  obtain ⟨z,d⟩ := a (fun _ => p) {0}
  have g := Marks.model_limit (X:=(L,(0:Locations 1))) h v
  exact ⟨z,(d.comp g).congr (fun i => base_single k A (fun _ : Fin 1 => p)
    ((Marks.model w (L,(0:Locations 1))).obs i) 0)⟩

set_option maxHeartbeats 600000 in
lemma change_base (k : ℤ) (o : Mesh 1) (N M : Shape) (P : Fin n → Label)
    (S : Finset (Fin n)) (y : Fin n → Site o.sides) :
    basedWord (beta 1 o.a) k N S y (localList o P) =
      ∑ T ∈ S.powerset,
       (∏ i ∈ S \ T, ((localList o P i).mean (beta 1 o.a) k M -
         (localList o P i).mean (beta 1 o.a) k N)) *
       basedWord (beta 1 o.a) k M T y (localList o P) := by
  let J := localList o P
  let β := beta 1 o.a
  let c := fun i => (J i).mean β k M - (J i).mean β k N
  let F := fun i => (J i).based β k M (y i)
  have b (T : Finset (Fin n)) : Continuous
      (fun U => (∏ i ∈ S \ T, c i) * ∏ i ∈ T, F i U) :=
    continuous_const.mul (continuous_finsetProd _ (fun i _ => ((J i).cont _).sub continuous_const))
  have e (i : Fin n) (U : Field o.sides) :
      (J i).based β k N (y i) U = F i U + c i := by
    dsimp only [F,c,LeafTest.based]
    ring
  change expectation β k (fun U => ∏ i ∈ S, (J i).based β k N (y i) U) =
    ∑ T ∈ S.powerset, (∏ i ∈ S \ T, c i) * expectation β k (fun U => ∏ i ∈ T, F i U)
  simp only [← expect_factor]
  rw [sum_mean_on _ _ S.powerset _ b]
  apply congrArg (expectation _ _)
  funext U
  simp only [e,prod_add]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma Known.borrow (a : Known k A X) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (c : Known k A (dimensions h p, (0:Locations 1)))
    (r : x.Approaches H X) (P : Fin n → Label) (S : Finset (Fin n)) :
    ∃ z, Tendsto (borrowed k ρ P S x) H (𝓝 z) := by
  choose b l using fun T => a P T
  choose d v using fun i => c.offset_limit (shorter_pos h p) (shorter h p (x.thermal r)) (P i)
  refine ⟨∑ T ∈ S.powerset, (∏ i ∈ S \ T, -d i) * b T,?_⟩
  have g := tendsto_finsetSum S.powerset fun T _ =>
    (tendsto_finsetProd (S \ T) fun i _ => (v i).neg).mul ((l T).comp r)
  refine g.congr fun i => ?_
  rw [borrowed,change_base k _ _ (Torus.cube (A (w i).a))]
  simp only [offset,neg_sub]
  rfl

lemma return_base (h : X.1 ∈ sizes) (p : 0 < ρ)
    (c : Known k A (dimensions h p, (0:Locations 1)))
    (r : x.Approaches H X) (P : Fin n → Label) (S : Finset (Fin n))
    (g : ∀ T, ∃ z, Tendsto (borrowed k ρ P T x) H (𝓝 z)) :
    ∃ z, Tendsto (baseWord k A P S ∘ x.obs) H (𝓝 z) := by
  choose b l using g
  choose d v using fun i => c.offset_limit (shorter_pos h p) (shorter h p (x.thermal r)) (P i)
  refine ⟨∑ T ∈ S.powerset, (∏ i ∈ S \ T, d i) * b T,?_⟩
  have y := tendsto_finsetSum S.powerset fun T _ =>
    (tendsto_finsetProd (S \ T) fun i _ => v i).mul (l T)
  refine y.congr fun i => ?_
  simp only [Function.comp_apply,baseWord,Marks.obs]
  rw [change_base k _ _ (shortShape ρ (w i))]
  rfl

#print axioms base_single
#print axioms Known.offset_limit
#print axioms change_base
#print axioms Known.borrow
#print axioms return_base

end YMCS.Marked.XJ.Match.GapContinuation
