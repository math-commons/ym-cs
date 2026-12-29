import GaugeTime
import Ordered

/-!
# The Wilson determinant is the full ordered trace

At a singular slice both sides are evaluated by their original
polynomial formulas, including when the full determinant vanishes.
-/

namespace YMCS.WholeTrace
open WilsonSlice TimeCycle Matrix GaugeTime Filter Topology
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (B C V : Fin (n+1) → Mat I)

def step (k : ℕ) (t : Fin (n+1)) :=
  Fock.lift k (rotation (V t)) * SliceWeight.weight k (top (C t)) (bottom I) (B t)

def value := Ordered.thermal (I ⊕ I) ℂ n (step B C V)

theorem regular (he : Even (Fintype.card I)) (d : ∀ t, (V t).det = 1)
    (l : ∀ t, (V t)ᴴ * V t = 1) (r : ∀ t, V t * (V t)ᴴ = 1)
    (h : ∀ t, IsUnit (B t)) :
    (dirac B C V).det = value B C V := by
  rw [raw_det B C V he d l,raw,Ordered.raw (fun t => advance (B t) (C t) (V t)) _ _
    (fun t => send _ _ _ (r t) (h t)),value]
  congr 1
  funext k t
  rw [step,Ordered.dress,advance,Fock.multiply,SliceWeight.factor _ _ _ _ (h t),
    prefactor _ _ _ (d t),he.neg_one_pow,one_mul,Matrix.mul_smul]

omit [DecidableEq I] in
theorem partial_cont {X : Type*} [TopologicalSpace X]
    {A : X → Fin (n+1) → Mat I} (h : ∀ t, Continuous (fun x => A x t)) (t : Fin (n+1)) :
    Continuous (fun x => partialProduct (A x) t) := by
  induction t using Fin.induction with
  | zero => simpa [partialProduct] using h 0
  | succ t ih =>
    simp_rw [first]
    exact (h t.succ).matrix_mul ih

theorem value_cont :
    Continuous (fun A : Fin (n+1) → Mat I => value A C V) := by
  unfold value Ordered.thermal
  apply continuous_finsetSum
  intro k _
  apply Continuous.matrix_trace
  apply partial_cont
  intro t
  exact continuous_const.matrix_mul
    ((SliceWeight.continuous_weight k.val (top (C t)) (bottom I)).comp (continuous_apply t))

theorem dirac_cont :
    Continuous (fun A : Fin (n+1) → Mat I => (dirac A C V).det) := by
  have h := (continuous_id (X := Fin (n+1) → Mat I)).matrix_blockDiagonal
  exact ((h.sub continuous_const).matrix_fromBlocks continuous_const continuous_const
    (h.sub continuous_const)).matrix_det

theorem identity (he : Even (Fintype.card I)) (d : ∀ t, (V t).det = 1)
    (l : ∀ t, (V t)ᴴ * V t = 1) (r : ∀ t, V t * (V t)ᴴ = 1)
    (h : ∀ t, (B t).PosSemidef) :
    (dirac B C V).det = value B C V := by
  let A (s : ℝ) (t : Fin (n+1)) := B t + s • (1 : Mat I)
  have a : Continuous A := by
    apply continuous_pi
    intro t
    exact continuous_const.add (continuous_id.smul continuous_const)
  have z : A 0 = B := by ext t i j; simp [A]
  have p : Tendsto A (𝓝[>] 0) (𝓝 B) := z ▸ a.continuousWithinAt
  apply (isClosed_eq (dirac_cont C V) (value_cont C V)).mem_of_tendsto p
  exact eventually_mem_nhdsWithin.mono fun s hs =>
    regular (A s) C V he d l r (fun t => (SliceWeight.loosen _ (h t) hs).isUnit)

end
end YMCS.WholeTrace
