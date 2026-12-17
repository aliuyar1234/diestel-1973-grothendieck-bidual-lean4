# Bounded Toeplitz products on the one-variable Fock space

**Research notes only.** I did not settle the unrestricted bounded-symbol question. These calculations are included to specify which approaches failed. They are outside the certified Diestel proof. No novelty or machine-verification claim is made for them.

On the classical Fock space with measure \(\pi^{-1}e^{-|z|^2}\,dA(z)\), can \(T_fT_g=0\) hold for nonzero \(f,g\in L^\infty(\mathbb C)\)? [Qin, September 2026](https://arxiv.org/abs/2609.20555) supplies bounded examples in dimension at least two, and a one-variable pair requiring growth outside the bounded class. His [November result](https://arxiv.org/abs/2611.12631) gives a positive result for common strict cone support in the Fourier variables. The present target has one variable, two factors, and both symbols bounded.

## 1. A weighted composition attempt

For \(0<d<1\), the symbol

\[
 g(w)=d^{-1}\exp((1-1/d)|w|^2)G(w/d)
\]

with a suitable entire function G induces \(T_g p(z)=G(z)p(dz)\) on polynomials. For example, take \(|G(u)|\le C\exp(d(1-d)|u|^2)\). Boundedness follows by substituting \(u=w/d\). For the operator identity put \(w=\sqrt d\,v\) in the integral and apply reproduction to \(G(v/\sqrt d)\,p(\sqrt d\,v)\) at \(\sqrt d\,z\). If a square-integrability issue arises at the displayed growth bound, the reproduction formula still follows by circle integration and the Gaussian majorant, since \(1-d<1\). Alternatively start with strict growth below \(d/2\) as well.

Every such construction with nonzero G runs into the same obstruction. If \(T_f T_g=0\), testing monomials gives

\[
 \int_{\mathbb C} f(z)G(z)z^j\bar z^k e^{-|z|^2}\,dA(z)=0
  \quad(j,k\ge0).
\]

Here \(G=T_g1\) belongs to Fock space. Cauchy–Schwarz gives exponential moments of every linear rate for the finite complex measure \(fG e^{-|z|^2}dA\). Its real Fourier transform therefore extends to an entire function of two complex variables with every derivative zero at the origin. Fourier uniqueness gives \(fG=0\) almost everywhere. Since the zeros of G are isolated, \(f=0\) almost everywhere. This obstruction also applies whenever the range contains all polynomial multiples of a single nonzero entire Fock function.

## 2. Can a one-variable Gaussian copy the higher-dimensional matrix cancellation?

I allowed the full class of centered complex quadratics in one variable, including the two pure square terms. A bounded Gaussian operator in this calculation has kernel

\[
 K_F(z,w)=c_F\exp((p_F z^2+2t_Fz\bar w+r_F\bar w^2)/2),
 \qquad c_F t_F\ne0 .
\]

Testing the vacuum and the adjoint vacuum gives \(|p_F|,|r_F|<1\). For a symbol
\(\exp((1-a)|w|^2+(b w^2+c\bar w^2)/2)\), completing the square gives \(D=a^2-bc\) and \((p,t,r)=(b,a,c)/D\). The real part of the quadratic form *after including the Fock weight* is positive definite, so \(D\ne0\) and \(\operatorname{Re}a\ge1\). The following matrix records the kernel up to its nonzero scalar factor.

\[
 M_F=t_F^{-1}
   \begin{pmatrix}1&-r_F\\p_F&t_F^2-p_F r_F\end{pmatrix},
 \qquad \det M_F=1.
\]

For two kernels, Gaussian integration over the middle variable gives, with \(h=1-r_Fp_G\ne0\),

\[
  p_{FG}=p_F+t_F^2p_G/h,\quad
  r_{FG}=r_G+t_G^2 r_F/h,\quad
  t_{FG}=t_Ft_G/h.
\]

Thus \(M_{FG}=M_F M_G\). The first row and first column of every factor are both strictly positive for the Hermitian form \(J=\operatorname{diag}(1,-1)\). Also \((M_F)_{22}=1/a\) for the displayed symbol, with strictly positive real part. Distinct kernels up to scale are linearly independent in any finite collection. Restrict to a generic complex line in the independent variables \(z,\bar w\) and differentiate the resulting exponentials of distinct multiples of the squared parameter.

### Why the four-by-four pattern cannot transfer

The equalities in [Qin's Table 1](https://arxiv.org/pdf/2609.20555#page=11) impose the following pattern on products \(A_i B_j\), where letters in the same position class denote equal products. Transposing and reversing the operator order poses no difficulty, since taking adjoints preserves bounded Gaussian kernels.

\[
 \begin{pmatrix}
 a&b&c&e\\
 b&d&e&f\\
 f&e&a&g\\
 e&c&g&d
 \end{pmatrix}.
\]

Suppose the four matrices in each factor are distinct. Normalize \(U_i=A_1^{-1}A_i\) and \(V_j=B_jB_4^{-1}\), so \(U_1=V_4=1\). All entries labelled e now equal the identity, and \(V_j=U_{5-j}^{-1}\). Put \(P=U_2\), \(Q=U_3\), \(W=U_4\). The six other pairings require

\[
 W=PQ^{-1}=QP=P^{-1}Q.
\]

Consequently \(P^2=Q^2\) and \(PQP^{-1}=Q^{-1}\). Conjugating \(Q^2\) by P gives \(Q^4=1\). In determinant one and dimension two, order dividing two implies a scalar sign. The case \(P^2=Q^2=1\) would give at most two distinct matrices. Thus \(P^2=Q^2=-1\) and \(PQ=-QP\). Diagonalizing P and rescaling an eigenvector puts P and Q into the simultaneous form

\[
     P_0=\begin{pmatrix}i&0\\0&-i\end{pmatrix},
     \qquad Q_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\]

Let \(D_1,\ldots,D_4\) be \(1,P_0,Q_0,-P_0Q_0\) and \(E_j=D_{5-j}^{-1}\). Undoing normalization expresses \(A_i=A D_i C^{-1}\) and \(B_j=C E_j B\) for invertible A, B and C. Set \(H=C^*JC\), let u be the first row of A and v the first column of B. The strict positivity just proved would imply

\[
   uD_i H^{-1}D_i^* u^*>0,\qquad
   v^*E_j^* H E_j v>0
\]

for every i and j. Direct two-by-two multiplication gives
\(\sum_i D_i K D_i^*=\sum_j E_j^* K E_j=2\operatorname{tr}(K)1\).
Summing forces both \(\operatorname{tr}(H^{-1})>0\) and \(\operatorname{tr}(H)>0\).
But \(\det H=-|\det C|^2<0\) and \(\operatorname{tr}(H^{-1})=\operatorname{tr}(H)/\det H\). This is impossible. The obstruction holds for every choice of coefficients realizing this pattern.

## 3. Other finite cancellations

A sum of two distinct centered Gaussian kernels on one side cannot annihilate a finite sum of distinct bounded-symbol Gaussian kernels on the other. If there are no uniquely represented products, \(A_1^{-1}A_2\) permutes the finite set of right matrices by left multiplication. This nonidentity determinant-one matrix has finite order and no eigenvalue one. Its sum of powers through one orbit vanishes, contradicting positivity of the real parts of the lower-right entries of the right matrices. Right multiplication gives the reversed assertion.

For a three-by-three pattern with no singleton, some product must occur three times, by parity. Normalize it to the identity and relabel so the factors become \(1,P,Q\) and their inverses. The other six entries come in inverse pairs. At most three values can occur, since each has multiplicity at least two. None can be a self-inverse value, as this would require a repeated or opposite pair of matrices on one side. Opposites violate positivity of the lower-right real part before normalization. Thus there are only two inverse values, forcing \(Q=P^{-1}\) and \(P^3=1\). The same vanishing sum of three powers gives a contradiction.

## Remaining gap

A general bounded symbol need not be a finite Gaussian sum. Even for finite sums the four-by-four trace argument deals with one specific pattern, and no implication from a hypothetical unrestricted zero product to that pattern has been established. Approximating kernels alone does not preserve an exact zero product. The unrestricted Fock question therefore remains unresolved in this lane.
