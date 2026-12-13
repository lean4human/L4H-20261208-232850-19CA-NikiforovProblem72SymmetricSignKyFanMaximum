import Target
import Mathlib

open scoped BigOperators Matrix
open NikiforovSignKyFan

private def rowSign {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (i : Fin (m+1)) : ℝ := A 0 0 * A 0 i

private def conjugated {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun i j => A 0 0 * rowSign A i * A i j * rowSign A j

private theorem signSquare {x : ℝ} (h : x = 1 ∨ x = -1) : x*x = 1 := by
  rcases h with h | h <;> norm_num [h]

private theorem signMul {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> norm_num [hx,hy]

private theorem rowSign_square {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hA : admissible A) (i : Fin (m+1)) : rowSign A i * rowSign A i = 1 :=
  signSquare (signMul (hA.2 0 0) (hA.2 0 i))

private theorem conjugated_admissible {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hA : admissible A) : admissible (conjugated A) := by
  constructor
  · ext i j
    have h := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => M i j) hA.1
    change A j i = A i j at h
    simp only [Matrix.transpose_apply, conjugated, h]
    ring
  · intro i j
    exact signMul
      (signMul (signMul (hA.2 0 0) (signMul (hA.2 0 0) (hA.2 0 i))) (hA.2 i j))
      (signMul (hA.2 0 0) (hA.2 0 j))

private theorem conjugated_first_row {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hA : admissible A) (j : Fin (m+1)) : conjugated A 0 j = 1 := by
  have h0 := signSquare (hA.2 0 0)
  have hj := signSquare (hA.2 0 j)
  unfold conjugated rowSign
  calc
    _ = (A 0 0 * A 0 0)^2 * (A 0 j * A 0 j) := by ring
    _ = 1 := by simp [h0,hj]

private theorem conjugated_normalized {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hA : admissible A) :
    ∃ bits : UpperTriangle m → Bool,
      conjugated A = (normalizedMatrix m bits).map (Int.castRingHom ℝ) := by
  classical
  let bits : UpperTriangle m → Bool := fun p =>
    decide (conjugated A p.1.1.succ p.1.2.succ = 1)
  refine ⟨bits, ?_⟩
  have hB := conjugated_admissible hA
  have hsym (i j : Fin (m+1)) : conjugated A j i = conjugated A i j :=
    congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => M i j) hB.1
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [normalizedMatrix, conjugated_first_row hA]
  · refine Fin.cases ?_ (fun b => ?_) j
    · calc
        conjugated A a.succ 0 = conjugated A 0 a.succ := hsym 0 a.succ
        _ = _ := by simp [normalizedMatrix, conjugated_first_row hA]
    · have hminmax : conjugated A (min a b).succ (max a b).succ = conjugated A a.succ b.succ := by
        rcases le_total a b with hab | hba
        · simp [min_eq_left hab, max_eq_right hab]
        · simp [min_eq_right hba, max_eq_left hba, hsym a.succ b.succ]
      rcases hB.2 a.succ b.succ with h | h <;>
        simp [normalizedMatrix, bits, hminmax, h]

private theorem squared_charpoly {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hA : admissible A) :
    (conjugated A * conjugated A).charpoly = (A*A).charpoly := by
  let D := Matrix.diagonal (rowSign A)
  have hD : D*D = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, rowSign_square hA]
  have hB : conjugated A = (A 0 0) • (D*A*D) := by
    ext i j
    simp [D, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, conjugated, mul_assoc]
  rw [hB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, signSquare (hA.2 0 0), one_smul]
  have hprod : (D*A*D)*(D*A*D) = D*(A*A)*D := by
    calc
      _ = D * A * (D*D) * A * D := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hD, Matrix.mul_one, Matrix.mul_assoc D A A]
  rw [hprod, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hD, Matrix.one_mul]

private theorem toEuclidean_mul {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A*B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  exact Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A B

private theorem toEuclidean_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.toEuclideanLin.charpoly = A.charpoly := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h : LinearMap.toMatrix b b A.toEuclideanLin = A :=
    (Matrix.toLin b b).symm_apply_apply A
  exact (LinearMap.charpoly_toMatrix A.toEuclideanLin b).symm.trans (congrArg Matrix.charpoly h)

private theorem adjoint_self_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) :
    (A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin).charpoly = (A*A).charpoly := by
  have hH : A.conjTranspose = A := by
    ext i j
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hA
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH, ← toEuclidean_mul, toEuclidean_charpoly]

private theorem conjugated_kyFan {m : ℕ} {k : ℕ} (hk : k ≤ m+1)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hA : admissible A) :
    kyFan k (conjugated A) = kyFan k A := by
  let T := A.toEuclideanLin
  let S := (conjugated A).toEuclideanLin
  have hT := adjoint_self_charpoly A hA.1
  have hS := adjoint_self_charpoly (conjugated A) (conjugated_admissible hA).1
  have hchar : (S.adjoint ∘ₗ S).charpoly = (T.adjoint ∘ₗ T).charpoly :=
    hS.trans ((squared_charpoly A hA).trans hT.symm)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+1))) = m+1 :=
    finrank_euclideanSpace_fin
  have heig := (S.isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff hdim
    T.isSymmetric_adjoint_comp_self hdim).2 hchar
  unfold kyFan
  apply Finset.sum_congr rfl
  intro i _
  change S.singularValues (i : ℕ) = T.singularValues (i : ℕ)
  rw [S.singularValues_of_lt hdim (lt_of_lt_of_le i.isLt hk),
    T.singularValues_of_lt hdim (lt_of_lt_of_le i.isLt hk), heig]

private theorem roots_mask {m k : ℕ} (bits : UpperTriangle m → Bool) (s : ℝ) :
    (maskPolynomial m k bits).eval s = 0 ↔
      ∃ xs ∈ (((normalizedMatrix m bits).charpoly.map (Int.castRingHom ℝ)).roots.sort).sublistsLen k,
        s ∈ signedSums xs := by
  classical
  unfold maskPolynomial
  simp [Polynomial.eval_list_prod, List.prod_eq_zero_iff, sub_eq_zero]

private theorem roots_product {m k : ℕ} (s : ℝ) :
    (∏ bits : UpperTriangle m → Bool, maskPolynomial m k bits).eval s = 0 ↔
      ∃ bits : UpperTriangle m → Bool, (maskPolynomial m k bits).eval s = 0 := by
  classical
  simp [Polynomial.eval_prod, Finset.prod_eq_zero_iff]

private theorem signedSums_le (xs : List ℝ) {s : ℝ} (hs : s ∈ signedSums xs) :
    s ≤ (xs.map abs).sum := by
  induction xs generalizing s with
  | nil => simp [signedSums] at hs; simp [hs]
  | cons x xs ih =>
    simp only [signedSums, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨t, ht, he | he⟩ := hs
    · simpa [he] using add_le_add (le_abs_self x) (ih ht)
    · simpa [he] using add_le_add (neg_le_abs x) (ih ht)

private theorem signedSums_attains (xs : List ℝ) : (xs.map abs).sum ∈ signedSums xs := by
  induction xs with
  | nil => simp [signedSums]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, signedSums, List.mem_flatMap]
    refine ⟨(xs.map abs).sum, ih, ?_⟩
    rcases le_total 0 x with hx | hx
    · simp [abs_of_nonneg hx]
    · simp [abs_of_nonpos hx]

private theorem sublist_take_sum_le {xs ys : List ℝ} (hsub : xs.Sublist ys)
    (hord : ys.SortedGE) : xs.sum ≤ (ys.take xs.length).sum := by
  induction hsub with
  | slnil => simp
  | @cons xs ys a hsub ih =>
    have hpair := List.sortedGE_iff_pairwise.mp hord
    have hy := List.sortedGE_iff_pairwise.mpr (List.pairwise_cons.mp hpair).2
    have hbound := (List.pairwise_cons.mp hpair).1
    cases hlen : xs.length with
    | zero => simp [List.length_eq_zero_iff.mp hlen]
    | succ k =>
      have hk : k < ys.length := by have := hsub.length_le; omega
      calc
        xs.sum ≤ (ys.take xs.length).sum := ih hy
        _ = (ys.take k).sum + ys[k] := by rw [hlen, List.take_succ_eq_append_getElem hk, List.sum_append]; simp
        _ ≤ ((a :: ys).take (k+1)).sum := by
          rw [List.take_succ_cons, List.sum_cons, add_comm a]
          exact add_le_add_right (hbound _ (List.getElem_mem hk)) _
  | @cons_cons xs ys a hsub ih =>
    have hy := List.sortedGE_iff_pairwise.mpr
      (List.pairwise_cons.mp (List.sortedGE_iff_pairwise.mp hord)).2
    simpa using add_le_add_left (ih hy) a

private theorem roots_square_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) :
    (A*A).charpoly.roots = A.charpoly.roots.map (fun x => x^2) := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hA.eigenvalues
  let U := hA.eigenvectorUnitary
  have h : A = Unitary.conjStarAlgAut ℝ _ U D := hA.spectral_theorem
  have hpoly : (A*A).charpoly = (D*D).charpoly := by
    rw [h, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp
  rw [hpoly]
  dsimp only [D]
  rw [Matrix.diagonal_mul_diagonal, Matrix.charpoly_diagonal]
  rw [Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    simp [Function.comp_def, pow_two]
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

private theorem abs_roots_eq_singular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) :
    (A.charpoly.roots.map abs).sort (· ≥ ·) =
      List.ofFn (fun i : Fin n => A.toEuclideanLin.singularValues (i : ℕ)) := by
  let T := A.toEuclideanLin
  have hH : A.IsHermitian := by
    ext i j
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hA
  have hroots : A.charpoly.roots.map abs =
      ((T.adjoint ∘ₗ T).charpoly.roots).map Real.sqrt := by
    rw [adjoint_self_charpoly A hA, roots_square_map A hH, Multiset.map_map]
    congr 1
    funext x
    simp [Real.sqrt_sq_eq_abs]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
    finrank_euclideanSpace_fin
  calc
    _ = (((T.adjoint ∘ₗ T).charpoly.roots).map Real.sqrt).sort (· ≥ ·) :=
      congrArg (fun M : Multiset ℝ => M.sort (· ≥ ·)) hroots
    _ = _ := by
      rw [T.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues hdim]
      simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
        Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, Multiset.coe_sort,
        ← T.singularValues_fin hdim]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      have hanti : Antitone (fun i : Fin n => T.singularValues (i : ℕ)) :=
        fun _ _ h => T.singularValues_antitone h
      exact hanti.sortedGE_ofFn

private theorem upperAndAttained (roots : List ℝ) (k : ℕ) (hk : k ≤ roots.length) :
    IsGreatest {s : ℝ | ∃ xs ∈ roots.sublistsLen k, s ∈ signedSums xs}
      ((((roots.map abs : List ℝ) : Multiset ℝ).sort (· ≥ ·)).take k).sum := by
  let top := ((roots.map abs : List ℝ) : Multiset ℝ).sort (· ≥ ·)
  have htop : (top : Multiset ℝ) = (roots.map abs : List ℝ) := Multiset.sort_eq _ _
  have htopLen : top.length = roots.length := by
    simpa using congrArg Multiset.card htop
  have hsorted : top.SortedGE :=
    List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  change IsGreatest _ (top.take k).sum
  constructor
  · have hsub : List.Subperm (top.take k) (roots.map abs) := by
      apply Multiset.coe_le.mp
      rw [← htop]
      exact Multiset.coe_le.mpr (List.take_sublist _ _).subperm
    obtain ⟨ys, hys, hysub⟩ := hsub
    obtain ⟨xs, hxs, hmap⟩ := List.sublist_map_iff.mp hysub
    have hlen : xs.length = k := by
      have h := hys.length_eq
      rw [hmap, List.length_map, List.length_take, htopLen, min_eq_left hk] at h
      exact h
    refine ⟨xs, List.mem_sublistsLen.mpr ⟨hxs, hlen⟩, ?_⟩
    rw [← hys.sum_eq, hmap]
    exact signedSums_attains xs
  · rintro s ⟨xs, hxs, hs⟩
    obtain ⟨hxs', hslen⟩ := List.mem_sublistsLen.mp hxs
    have hsub : List.Subperm (xs.map abs) top := by
      apply Multiset.coe_le.mp
      rw [htop]
      exact Multiset.coe_le.mpr (hxs'.map abs).subperm
    obtain ⟨ys, hys, hysub⟩ := hsub
    have hlen : ys.length = k := by simpa [hslen] using hys.length_eq
    exact (signedSums_le _ hs).trans (by
      rw [← hys.sum_eq, ← hlen]
      exact sublist_take_sum_le hysub hsorted)

private theorem sum_take_singular {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hk : k ≤ n) :
    ((List.ofFn (fun i : Fin n => A.toEuclideanLin.singularValues (i : ℕ))).take k).sum =
      kyFan k A := by
  have htake : (List.ofFn (fun i : Fin n => A.toEuclideanLin.singularValues (i : ℕ))).take k =
      List.ofFn (fun i : Fin k => A.toEuclideanLin.singularValues (i : ℕ)) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i h₁ h₂
      simp
  rw [htake, List.sum_ofFn]
  rfl

private theorem mask_admissible {m : ℕ} (bits : UpperTriangle m → Bool) :
    admissible ((normalizedMatrix m bits).map (Int.castRingHom ℝ)) := by
  constructor
  · ext i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j <;> simp [normalizedMatrix]
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp [normalizedMatrix]
      · simp [normalizedMatrix, min_comm, max_comm]
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · simp [normalizedMatrix]
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp [normalizedMatrix]
      · simp only [Matrix.map_apply, normalizedMatrix, Fin.cases_succ]
        split_ifs <;> simp

private theorem mask_maximum {m k : ℕ} (bits : UpperTriangle m → Bool) (hk : k ≤ m+1) :
    IsGreatest {x : ℝ | (maskPolynomial m k bits).eval x = 0}
      (kyFan k ((normalizedMatrix m bits).map (Int.castRingHom ℝ))) := by
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := (normalizedMatrix m bits).map (Int.castRingHom ℝ)
  have hA : admissible A := mask_admissible bits
  have hP : (normalizedMatrix m bits).charpoly.map (Int.castRingHom ℝ) = A.charpoly :=
    (Matrix.charpoly_map _ _).symm
  have hSpectrum := abs_roots_eq_singular A hA.1
  have hlen : A.charpoly.roots.sort.length = m+1 := by
    simpa using congrArg List.length hSpectrum
  have hgreat := upperAndAttained A.charpoly.roots.sort k (hlen ▸ hk)
  have heq :
      {x : ℝ | (maskPolynomial m k bits).eval x = 0} =
      {s : ℝ | ∃ xs ∈ A.charpoly.roots.sort.sublistsLen k, s ∈ signedSums xs} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, roots_mask, hP]
  rw [heq]
  simp only [← Multiset.map_coe, Multiset.sort_eq, hSpectrum, sum_take_singular A hk] at hgreat
  exact hgreat

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n k hk hn
  cases n with
  | zero => omega
  | succ m =>
    let value (b : UpperTriangle m → Bool) :=
      kyFan k ((normalizedMatrix m b).map (Int.castRingHom ℝ))
    obtain ⟨best, _, hbest⟩ := Finset.exists_max_image
      (Finset.univ : Finset (UpperTriangle m → Bool)) value Finset.univ_nonempty
    have hmaximum :
        IsGreatest {x : ℝ | (∏ b : UpperTriangle m → Bool, maskPolynomial m k b).eval x = 0}
          (value best) := by
      constructor
      · exact (roots_product (value best)).mpr ⟨best, (mask_maximum best hn).1⟩
      · intro x hx
        obtain ⟨b, hb⟩ := (roots_product x).mp hx
        exact ((mask_maximum b hn).2 hb).trans (hbest b (Finset.mem_univ b))
    have hcandidate : candidate (m+1) k = value best := by
      unfold candidate
      exact hmaximum.csSup_eq
    constructor
    · intro A hA
      obtain ⟨bits, hbits⟩ := conjugated_normalized A hA
      rw [← conjugated_kyFan hn A hA, hbits, hcandidate]
      exact hbest bits (Finset.mem_univ bits)
    · exact ⟨(normalizedMatrix m best).map (Int.castRingHom ℝ), mask_admissible best,
        hcandidate.symm⟩
