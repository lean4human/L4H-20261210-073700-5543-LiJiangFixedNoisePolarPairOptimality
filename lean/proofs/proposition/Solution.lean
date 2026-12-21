-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.Recovery.LiJiangPolarPairOptimalityRefutation

open scoped CStarAlgebra ComplexOrder MatrixOrder
open D5.S3.Quantum.Recovery.LiJiangPolarPairOptimalityRefutation

/-- `CFC.sqrt_unique` with every structure argument taken by unification, so applying it to an
upstream term reuses the instances that upstream already elaborated. -/
private theorem sqrt_unique_gen {A : Type*} {_ : PartialOrder A} {_ : NonUnitalRing A}
    {_ : TopologicalSpace A} {_ : StarRing A} {_ : Module ℝ A} {_ : SMulCommClass ℝ A A}
    {_ : IsScalarTower ℝ A A} {_ : StarOrderedRing A}
    {_ : NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint} {_ : NonnegSpectrumClass ℝ A}
    {_ : IsSemitopologicalRing A} {_ : T2Space A} {a b : A} (h : b * b = a) (hb : 0 ≤ b) :
    CFC.sqrt a = b :=
  CFC.sqrt_unique h hb

private theorem polar_eq (d : ℕ) (p : ℝ) (chi : Fin d → ℂ) :
    LiJiangPolarPair.sourcePolar d p chi = sourcePolar d p chi := by
  let C := LiJiangPolarPair.sourceC d p chi
  let gram := C.conjTranspose * C
  let root := CFC.sqrt (A := Matrix (Fin d) (Fin d) ℂ) gram
  have gram_nonneg : 0 ≤ gram := by
    apply Matrix.PosSemidef.nonneg
    change (C.conjTranspose * C).PosSemidef
    exact Matrix.posSemidef_conjTranspose_mul_self C
  have root_nonneg : 0 ≤ root := by
    change 0 ≤ CFC.sqrt gram
    exact CFC.sqrt_nonneg _
  have root_sq : root * root = gram := by
    change CFC.sqrt gram * CFC.sqrt gram = gram
    exact CFC.sqrt_mul_sqrt_self gram gram_nonneg
  have mapped_nonneg : 0 ≤ CStarMatrix.ofMatrix root :=
    map_nonneg CStarMatrix.ofMatrixStarAlgEquiv root_nonneg
  have mapped_sq :
      CStarMatrix.ofMatrix root * CStarMatrix.ofMatrix root = CStarMatrix.ofMatrix gram :=
    (map_mul CStarMatrix.ofMatrixStarAlgEquiv root root).symm.trans
      (congrArg CStarMatrix.ofMatrix root_sq)
  change C * root⁻¹ = _
  unfold D5.S3.Quantum.Recovery.LiJiangPolarPairOptimalityRefutation.sourcePolar
  dsimp only
  congr 2
  rw [Equiv.eq_symm_apply]
  symm
  apply sqrt_unique_gen
  · infer_instance
  · infer_instance
  · exact mapped_sq
  · exact mapped_nonneg

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  apply result
  unfold claim
  intro d hd p hp hp1 chi hchi C D hC hD hrank
  have comparison := h d hd p hp hp1 chi hchi C D hC hD hrank
  simp only [← polar_eq d p chi]
  exact comparison
