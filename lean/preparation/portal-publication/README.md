# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fixed-noise optimality of the Li–Jiang polar encoder and partial-trace decoder

## Original statement

    For every integer $d\ge 2$, every real $0<p<1$, and every unit vector $\chi\in H_S$, is the pair consisting of Li and Jiang’s polar encoder $\mathcal{C}_{V_p(\chi)}$ and the partial trace $\operatorname{tr}_S$ exactly optimal for entanglement fidelity under the fixed noise $\mathcal{N}_p$?
    
    Equivalently, does every completely positive trace-nonincreasing encoder–decoder pair $(\mathcal{C},\mathcal{D})$ with $\operatorname{rank}J(\mathcal{C})\le 1$ satisfy
    
    $$
    F_e(\tau,\mathcal{D}\circ\mathcal{N}_p\circ\mathcal{C})
    \;\le\;
    F_e(\tau,\operatorname{tr}_S\circ\mathcal{N}_p\circ\mathcal{C}_{V_p(\chi)})\;?
    $$

## Source or original work

    Bikun Li and Liang Jiang, High-Rank Encoding Can Improve Approximate Quantum Error Correction, arXiv:2609.00778v1, 1 September 2026. Supplement §S3, p. 17, final paragraph after Eq. (S64). The encoder is defined on p. 16 in Eq. (S60), the admissible class on p. 3 in Eq. (13), and the noise on p. 4 in Eqs. (18)–(23).

## Definitions and assumptions

    Let $H_L=H_S=\mathbb{C}^d$, $H_C=H_L\otimes H_S$, and $\tau=I_L/d$. The encoder maps $\mathcal{L}(H_L)$ to $\mathcal{L}(H_C)$, and the decoder maps in the reverse direction. Here $\mathcal{L}(H)$ is the space of linear operators on $H$, and $J(\mathcal{C})$ is the input-first Choi matrix used in Eq. (13). The decoder has unrestricted Choi rank.
    
    Write $|\psi_\tau\rangle=d^{-1/2}\sum_{i=0}^{d-1}|ii\rangle$ and $P=|\psi_\tau\rangle\langle\psi_\tau|$ on $H_C$. The noise coefficients on p. 4 are
    
    $$
    \begin{aligned}
    \lambda_1&=1-\frac{p}{d^2-2},&
    \lambda_4&=\frac{d^2-1+p}{d^2},&
    \lambda_5&=\frac{1-p}{d^2},\\
    \lambda_2&=\frac{(1-\lambda_1)(d^2\lambda_1-1)}{d^2\lambda_4},&
    \lambda_3&=\frac{2(1-\lambda_1)^2}{d^2\lambda_4}.
    \end{aligned}
    $$
    
    Equations (18), (19) and (22) give the following operators.
    
    $$
    \begin{aligned}
    Q_p&=\sqrt{d}\left(\sqrt{\frac{\lambda_4}{d^2-1}}(I_C-P)+\sqrt{\lambda_5}P\right),\\
    D_j&=I_L\otimes\langle j|_S,\qquad B_{ij}=Q_pD_i^\dagger D_j,\\
    E_{ij}&=\frac{|ij\rangle\langle\psi_\tau|-\sqrt{\lambda_5}B_{ij}^\dagger}{\sqrt{\lambda_4}}.
    \end{aligned}
    $$
    
    The decoder $\operatorname{tr}_S$ traces out the second factor. The noise acts on every $X\in\mathcal{L}(H_C)$ by Eq. (23).
    
    $$
    \mathcal{N}_p(X)=
     \lambda_3\operatorname{tr}(X)I_C
     +(\lambda_1-\lambda_3)\operatorname{tr}_S(Q_pXQ_p)\otimes I_S
     +\lambda_2\sum_{i,j=0}^{d-1}E_{ij}XE_{ij}^\dagger.
    $$
    
    The polar construction in Eq. (S60) uses the inverse of the positive square root of the Gram matrix.
    
    $$
    \begin{aligned}
    C_p(\chi)&=Q_p(I_L\otimes|\chi\rangle),\\
    V_p(\chi)&=C_p(\chi)\big(C_p(\chi)^\dagger C_p(\chi)\big)^{-1/2},\\
    \mathcal{C}_{V_p(\chi)}(X)&=V_p(\chi)X V_p(\chi)^\dagger.
    \end{aligned}
    $$
    
    On $H_{L'}\otimes H_L$, use the same maximally entangled vector with $H_{L'}$ a reference copy of $H_L$. The fidelity in Eq. (1) is the overlap before any normalization by the output trace.
    
    $$
    F_e(\tau,\Phi)=
     \langle\psi_\tau|(\mathrm{id}_{L'}\otimes\Phi)
     (|\psi_\tau\rangle\langle\psi_\tau|)|\psi_\tau\rangle.
    $$

## Source attribution

Authors: Bikun Li, Liang Jiang

Location: Supplement §S3, p. 17, final paragraph after Eq. (S64). The encoder is defined on p. 16 in Eq. (S60), the admissible class on p. 3 in Eq. (13), and the noise on p. 4 in Eqs. (18)–(23).

Li and Jiang establish the optimal quadratic coefficient in Corollary S1 and Eqs. (S63)–(S64). TrureTuring’s fixed Lean declaration refutes the finite-noise claim by exhibiting an isometric rank-one competitor at d = 2 and p = 9/13 with the same decoder and strictly greater fidelity.

Previous manuscript commit: `e86f17b3d716e0bfef1d27be73070e2502c77b2c`

## 中文题面

对每个整数 $d\ge 2$、每个实数 $0<p<1$ 和每个单位向量 $\chi\in H_S$，在固定噪声 $\mathcal{N}_p$ 下，Li 与 Jiang 构造的极分解编码器 $\mathcal{C}_{V_p(\chi)}$ 与偏迹解码器 $\operatorname{tr}_S$ 是否恰好达到最优纠缠保真度？

等价地，任意完全正且迹不增的编码器与解码器对 $(\mathcal{C},\mathcal{D})$，只要 $\operatorname{rank}J(\mathcal{C})\le 1$，是否都满足

$$
F_e(\tau,\mathcal{D}\circ\mathcal{N}_p\circ\mathcal{C})
\;\le\;
F_e(\tau,\operatorname{tr}_S\circ\mathcal{N}_p\circ\mathcal{C}_{V_p(\chi)})\;?
$$
