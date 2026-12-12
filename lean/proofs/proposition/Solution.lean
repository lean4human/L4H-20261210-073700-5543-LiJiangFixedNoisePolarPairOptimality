-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.Recovery.LiJiangPolarPairOptimalityRefutation

open scoped CStarAlgebra ComplexOrder MatrixOrder
open D5.S3.Quantum.Recovery.LiJiangPolarPairOptimalityRefutation

private theorem polar_eq (d : ℕ) (p : ℝ) (chi : Fin d → ℂ) :
    LiJiangPolarPair.sourcePolar d p chi = sourcePolar d p chi := by
  let C := LiJiangPolarPair.sourceC d p chi
  let gram := C.conjTranspose * C
  let root := CFC.sqrt (A := Matrix (Fin d) (Fin d) ℂ) gram
  have gram_nonneg : 0 ≤ gram := by
    apply Matrix.PosSemidef.nonneg
    change (C.conjTranspose * C).PosSemidef
    first | exact Matrix.posSemidef_conjTranspose_mul_self C | exact?
  have root_nonneg : 0 ≤ root := by
    change 0 ≤ CFC.sqrt gram
    first | exact CFC.sqrt_nonneg _ | exact?
  have root_sq : root * root = gram := by
    change CFC.sqrt gram * CFC.sqrt gram = gram
    first
    | exact CFC.sqrt_mul_sqrt_self gram gram_nonneg
    | exact CFC.sqrt_mul_sqrt_self gram_nonneg
    | rw [← pow_two]
      first | exact CFC.sq_sqrt gram gram_nonneg | exact CFC.sq_sqrt gram_nonneg | exact?
  have mapped_nonneg : 0 ≤ CStarMatrix.ofMatrix root :=
    map_nonneg CStarMatrix.ofMatrixStarAlgEquiv root_nonneg
  have mapped_sq :
      CStarMatrix.ofMatrix root * CStarMatrix.ofMatrix root = CStarMatrix.ofMatrix gram :=
    (map_mul CStarMatrix.ofMatrixStarAlgEquiv root root).symm.trans
      (congrArg CStarMatrix.ofMatrix root_sq)
  have sqrt_eq :
      CFC.sqrt (CStarMatrix.ofMatrix gram) = CStarMatrix.ofMatrix root := by
    apply CFC.sqrt_unique _ mapped_nonneg
    exact mapped_sq
  change C * root⁻¹ = C * (CStarMatrix.ofMatrix.symm (CFC.sqrt (CStarMatrix.ofMatrix gram)))⁻¹
  rw [sqrt_eq] <;> rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  apply result
  unfold claim
  intro d hd p hp hp1 chi hchi C D hC hD hrank
  have comparison := h d hd p hp hp1 chi hchi C D hC hD hrank
  simp only [← polar_eq d p chi]
  exact comparison
