import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Data.List.Sublists
import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Polynomial.Roots

open scoped BigOperators

/-- The admissible real symmetric sign matrices, with both signs allowed on the diagonal. -/
def NikiforovSignKyFan.admissible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ i j, A i j = 1 ∨ A i j = -1

/-- Singular values are zero-indexed and counted with multiplicity. -/
noncomputable def NikiforovSignKyFan.kyFan {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin k, (Matrix.toEuclideanLin A).singularValues (i : ℕ)

/-- The upper triangle of the block after removing the first row and column. -/
abbrev NikiforovSignKyFan.UpperTriangle (m : ℕ) :=
  {p : Fin m × Fin m // p.1 ≤ p.2}

/-- The integer matrix with all ones in its first row and column and sign bits in its block. -/
def NikiforovSignKyFan.normalizedMatrix (m : ℕ) (bits : UpperTriangle m → Bool) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i j => Fin.cases 1 (fun a => Fin.cases 1 (fun b =>
    if bits ⟨(min a b, max a b), (min_le_left a b).trans (le_max_left a b)⟩
    then 1 else -1) j) i

/-- All sums obtained by independently giving either sign to each list entry. -/
def NikiforovSignKyFan.signedSums : List ℝ → List ℝ
  | [] => [0]
  | x :: xs => (signedSums xs).flatMap fun s => [x + s, -x + s]

/-- For a sign mask, form one linear factor for each signed sum over k root positions. -/
noncomputable def NikiforovSignKyFan.maskPolynomial (m k : ℕ)
    (bits : UpperTriangle m → Bool) : Polynomial ℝ := by
  classical
  exact let roots := ((normalizedMatrix m bits).charpoly.map (Int.castRingHom ℝ)).roots.sort
    (roots.sublistsLen k).flatMap signedSums
      |>.map (fun s => Polynomial.X - Polynomial.C s)
      |>.prod

/-- A finite algebraic candidate evaluated from sign bits and polynomial roots. -/
noncomputable def NikiforovSignKyFan.candidate (n k : ℕ) : ℝ := by
  classical
  exact let m := n - 1
    let p : Polynomial ℝ := ∏ bits : UpperTriangle m → Bool, maskPolynomial m k bits
    sSup {x : ℝ | p.eval x = 0}

/-- Nikiforov, arXiv:1502.00359v1, §7, Problem 7.2, in exact algebraic form. -/
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n →
    (∀ A : Matrix (Fin n) (Fin n) ℝ, NikiforovSignKyFan.admissible A →
      NikiforovSignKyFan.kyFan k A ≤ NikiforovSignKyFan.candidate n k) ∧
    (∃ A : Matrix (Fin n) (Fin n) ℝ, NikiforovSignKyFan.admissible A ∧
      NikiforovSignKyFan.kyFan k A = NikiforovSignKyFan.candidate n k)
