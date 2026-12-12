import Mathlib

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder Kronecker

abbrev LiJiangPolarPair.MatrixMap (A B R : Type*) [Semiring R] :=
  Matrix A A R →ₗ[R] Matrix B B R

/-- Partial trace over the second tensor factor. -/
noncomputable def LiJiangPolarPair.partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

private theorem partialTraceRight_add {A B : Type*} [Fintype B]
    (X Y : Matrix (A × B) (A × B) ℂ) :
    LiJiangPolarPair.partialTraceRight (X + Y) =
      LiJiangPolarPair.partialTraceRight X + LiJiangPolarPair.partialTraceRight Y := by
  ext a c
  simp [LiJiangPolarPair.partialTraceRight, Finset.sum_add_distrib]

private theorem partialTraceRight_smul {A B : Type*} [Fintype B]
    (z : ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    LiJiangPolarPair.partialTraceRight (z • X) =
      z • LiJiangPolarPair.partialTraceRight X := by
  refine Matrix.ext fun a c => ?_
  change (∑ b : B, z * X (a, b) (c, b)) = z * (∑ b : B, X (a, b) (c, b))
  exact (Finset.mul_sum _ _ _).symm

noncomputable def LiJiangPolarPair.discardMemory {d r : ℕ} :
    LiJiangPolarPair.MatrixMap (Fin d × Fin r) (Fin d) ℂ where
  toFun := LiJiangPolarPair.partialTraceRight
  map_add' := partialTraceRight_add
  map_smul' := partialTraceRight_smul

/-- Normalized maximally entangled vector and its rank-one density matrix. -/
noncomputable def LiJiangPolarPair.maxEntangledVector (ι : Type*) [Fintype ι]
    [DecidableEq ι] (i : ι × ι) : ℂ :=
  if i.1 = i.2 then ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) else 0

noncomputable def LiJiangPolarPair.maxEntangled (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.vecMulVec (LiJiangPolarPair.maxEntangledVector ι)
    (star (LiJiangPolarPair.maxEntangledVector ι))

/-- Kraus sum with the same family on both sides for a completely positive map. -/
noncomputable def LiJiangPolarPair.ofKraus {A B R : Type*} [Fintype A] [DecidableEq A]
    [Star R] [CommSemiring R] {κ : Type*} [Fintype κ]
    (M N : κ → Matrix B A R) : LiJiangPolarPair.MatrixMap A B R :=
  ∑ k : κ, {
    toFun X := M k * X * (N k).conjTranspose
    map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' r x := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  }

/-- Tensor product of matrix maps in the product bases. -/
noncomputable def LiJiangPolarPair.tensorMap {A B C D R : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq C]
    [CommSemiring R] (M₁ : LiJiangPolarPair.MatrixMap A B R)
    (M₂ : LiJiangPolarPair.MatrixMap C D R) : LiJiangPolarPair.MatrixMap (A × C) (B × D) R :=
  let h₁ := LinearMap.toMatrix
    (Module.Basis.tensorProduct (Matrix.stdBasis R A A) (Matrix.stdBasis R C C))
    (Module.Basis.tensorProduct (Matrix.stdBasis R B B) (Matrix.stdBasis R D D))
    (TensorProduct.map M₁ M₂)
  let r₁ := Equiv.prodProdProdComm B B D D
  let r₂ := Equiv.prodProdProdComm A A C C
  let h₂ := Matrix.reindex r₁ r₂ h₁
  Matrix.toLin (Matrix.stdBasis R (A × C) (A × C)) (Matrix.stdBasis R (B × D) (B × D)) h₂

/-- Choi matrix in output-first order, before the swap to the paper's order. -/
noncomputable def LiJiangPolarPair.outputFirstChoi {A B R : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [RCLike R]
    (M : LiJiangPolarPair.MatrixMap A B R) : Matrix (B × A) (B × A) R :=
  fun (j₁, i₁) (j₂, i₂) => M (Matrix.single i₁ i₂ 1) j₁ j₂

/-- Noise coefficients of the high-rank example on p. 4. -/
noncomputable def LiJiangPolarPair.lambda1 (d : ℕ) (p : ℝ) : ℝ := 1 - p / ((d : ℝ)^2 - 2)
noncomputable def LiJiangPolarPair.lambda4 (d : ℕ) (p : ℝ) : ℝ := ((d : ℝ)^2 - 1 + p) / (d : ℝ)^2
noncomputable def LiJiangPolarPair.lambda5 (d : ℕ) (p : ℝ) : ℝ := (1 - p) / (d : ℝ)^2
noncomputable def LiJiangPolarPair.lambda2 (d : ℕ) (p : ℝ) : ℝ :=
  (1 - LiJiangPolarPair.lambda1 d p) * ((d : ℝ)^2 * LiJiangPolarPair.lambda1 d p - 1) /
    ((d : ℝ)^2 * LiJiangPolarPair.lambda4 d p)
noncomputable def LiJiangPolarPair.lambda3 (d : ℕ) (p : ℝ) : ℝ :=
  2 * (1 - LiJiangPolarPair.lambda1 d p)^2 / ((d : ℝ)^2 * LiJiangPolarPair.lambda4 d p)

/-- The positive matrix Q from Eq. (18). -/
noncomputable def LiJiangPolarPair.sourceQ (d : ℕ) (p : ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (Real.sqrt (d : ℝ) : ℂ) •
    ((Real.sqrt (LiJiangPolarPair.lambda4 d p / ((d : ℝ)^2 - 1)) : ℂ) •
      (1 - LiJiangPolarPair.maxEntangled (Fin d)) +
     (Real.sqrt (LiJiangPolarPair.lambda5 d p) : ℂ) • LiJiangPolarPair.maxEntangled (Fin d))

/-- I_L tensor bra(j), tracing out the right factor. -/
noncomputable def LiJiangPolarPair.sourceD (d : ℕ) (j : Fin d) : Matrix (Fin d) (Fin d × Fin d) ℂ :=
  fun a b => if a = b.1 ∧ j = b.2 then 1 else 0

noncomputable def LiJiangPolarPair.sourceB (d : ℕ) (p : ℝ) (ij : Fin d × Fin d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  LiJiangPolarPair.sourceQ d p * (LiJiangPolarPair.sourceD d ij.1).conjTranspose * LiJiangPolarPair.sourceD d ij.2

/-- The operators E_ij from Eq. (22). -/
noncomputable def LiJiangPolarPair.sourceE (d : ℕ) (p : ℝ) (ij : Fin d × Fin d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((Real.sqrt (LiJiangPolarPair.lambda4 d p))⁻¹ : ℂ) •
    (Matrix.vecMulVec (fun a => if a = ij then (1 : ℂ) else 0)
       (star (LiJiangPolarPair.maxEntangledVector (Fin d))) -
     (Real.sqrt (LiJiangPolarPair.lambda5 d p) : ℂ) • (LiJiangPolarPair.sourceB d p ij).conjTranspose)

/-- The noise channel on code matrices from Eq. (23). -/
noncomputable def LiJiangPolarPair.sourceNoise (d : ℕ) (p : ℝ) :
    LiJiangPolarPair.MatrixMap (Fin d × Fin d) (Fin d × Fin d) ℂ where
  toFun X :=
    (LiJiangPolarPair.lambda3 d p : ℂ) • (Matrix.trace X • (1 : Matrix _ _ ℂ)) +
    ((LiJiangPolarPair.lambda1 d p - LiJiangPolarPair.lambda3 d p : ℝ) : ℂ) •
      Matrix.kronecker (LiJiangPolarPair.partialTraceRight
        (LiJiangPolarPair.sourceQ d p * X * LiJiangPolarPair.sourceQ d p))
        (1 : Matrix (Fin d) (Fin d) ℂ) +
    (LiJiangPolarPair.lambda2 d p : ℂ) • ∑ ij,
      LiJiangPolarPair.sourceE d p ij * X * (LiJiangPolarPair.sourceE d p ij).conjTranspose
  map_add' X Y := by
    ext a b
    simp [Matrix.trace_add, partialTraceRight_add,
      Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_add_distrib,
      smul_eq_mul, add_mul, mul_add]
    ring
  map_smul' z X := by
    have htrace : LiJiangPolarPair.partialTraceRight
        (z • (LiJiangPolarPair.sourceQ d p * X * LiJiangPolarPair.sourceQ d p)) =
        z • LiJiangPolarPair.partialTraceRight
          (LiJiangPolarPair.sourceQ d p * X * LiJiangPolarPair.sourceQ d p) :=
      map_smul (LiJiangPolarPair.discardMemory (d := d) (r := d)) z _
    ext a b
    simp [Matrix.trace_smul, htrace,
      Matrix.kroneckerMap_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.mul_sum]
    simp only [← Finset.mul_sum]
    ring

/-- The matrix Q(I tensor chi) from Eq. (S60). -/
noncomputable def LiJiangPolarPair.sourceC (d : ℕ) (p : ℝ) (chi : Fin d → ℂ) :
    Matrix (Fin d × Fin d) (Fin d) ℂ :=
  LiJiangPolarPair.sourceQ d p * Matrix.of
    (fun (a : Fin d × Fin d) (b : Fin d) => if a.1 = b then chi a.2 else 0)

/-- The polar encoder from Eq. (S60), using the inverse of the positive Gram square root. -/
noncomputable def LiJiangPolarPair.sourcePolar (d : ℕ) (p : ℝ) (chi : Fin d → ℂ) :
    Matrix (Fin d × Fin d) (Fin d) ℂ :=
  if hd : 0 < d then
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let C := LiJiangPolarPair.sourceC d p chi
    C * (CStarMatrix.ofMatrix.symm
      (CFC.sqrt (A := CStarMatrix (Fin d) (Fin d) ℂ)
        (CStarMatrix.ofMatrix (C.conjTranspose * C))))⁻¹
  else
    0

/-- The linear matrix action of a completely positive map. -/
noncomputable def LiJiangPolarPair.matrixAction {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (f : CompletelyPositiveMap (CStarMatrix a a ℂ) (CStarMatrix b b ℂ)) :
    LiJiangPolarPair.MatrixMap a b ℂ :=
  CStarMatrix.ofMatrixₗ.symm.toLinearMap.comp
    (f.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap)

/-- Original trace-nonincreasing constraint on every positive semidefinite input. -/
def LiJiangPolarPair.TraceNonincreasing {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (f : CompletelyPositiveMap (CStarMatrix a a ℂ) (CStarMatrix b b ℂ)) : Prop :=
  ∀ X : Matrix a a ℂ, X.PosSemidef →
    (Matrix.trace (LiJiangPolarPair.matrixAction f X)).re ≤ (Matrix.trace X).re

/-- Choi matrix in the paper's input-first convention. -/
noncomputable def LiJiangPolarPair.inputFirstChoi {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (f : LiJiangPolarPair.MatrixMap a b ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  Matrix.reindex (Equiv.prodComm b a) (Equiv.prodComm b a)
    (LiJiangPolarPair.outputFirstChoi f)

/-- Canonical-purification overlap for I/d before output normalization. -/
noncomputable def LiJiangPolarPair.entanglementFidelity (d : ℕ)
    (f : LiJiangPolarPair.MatrixMap (Fin d) (Fin d) ℂ) : ℝ :=
  let psi := LiJiangPolarPair.maxEntangledVector (Fin d)
  (dotProduct (star psi)
    ((LiJiangPolarPair.tensorMap f LinearMap.id
      (LiJiangPolarPair.maxEntangled (Fin d))).mulVec psi)).re

/-- Fixed-noise optimality of the polar encoder and the right partial trace. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p : ℝ, 0 < p → p < 1 →
  ∀ chi : Fin d → ℂ, (∑ i, Complex.normSq (chi i)) = 1 →
  ∀ C : CompletelyPositiveMap (CStarMatrix (Fin d) (Fin d) ℂ)
      (CStarMatrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
  ∀ D : CompletelyPositiveMap (CStarMatrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      (CStarMatrix (Fin d) (Fin d) ℂ),
    LiJiangPolarPair.TraceNonincreasing C → LiJiangPolarPair.TraceNonincreasing D →
    (LiJiangPolarPair.inputFirstChoi (LiJiangPolarPair.matrixAction C)).rank ≤ 1 →
    LiJiangPolarPair.entanglementFidelity d
      ((LiJiangPolarPair.matrixAction D).comp
        ((LiJiangPolarPair.sourceNoise d p).comp (LiJiangPolarPair.matrixAction C))) ≤
    LiJiangPolarPair.entanglementFidelity d
      ((LiJiangPolarPair.discardMemory (d := d) (r := d)).comp
        ((LiJiangPolarPair.sourceNoise d p).comp
          (LiJiangPolarPair.ofKraus (fun _ : Unit => LiJiangPolarPair.sourcePolar d p chi)
            (fun _ : Unit => LiJiangPolarPair.sourcePolar d p chi))))
