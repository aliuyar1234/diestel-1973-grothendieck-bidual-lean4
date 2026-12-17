# Bounded Toeplitz products on the Bergman space of the disk

**Research notes only.** I did not settle the problem for general bounded symbols. This is a record of the approach and the obstacle, outside the verified proof about Grothendieck spaces. I make no priority or machine-verification claim for the calculations below.

For the unweighted Bergman projection \(P\) of the disk, does \(T_fT_g=0\), where \(T_h=PM_h\), force one of the two essentially bounded symbols to vanish almost everywhere? See the discussion on [page 2 of Qin](https://arxiv.org/pdf/2609.20555#page=2) for the general problem and [Wang and Zhao](https://arxiv.org/abs/2610.26139) for a harmonic case.

## 1. Looking for cancellations on a strip

A conformal change of variables to \(0<\operatorname{Im}z<\pi\) gives a unitarily equivalent problem. Pull back functions with the complex derivative of the conformal map as the multiplier. This is unitary on the ambient area spaces, preserves holomorphicity and intertwines the multiplication operators with pullbacks of their symbols.

Write \(z=x+iy\). Partial Fourier transformation in \(x\) takes a holomorphic square-integrable function to \(h(t)e^{-ty}\), by the Cauchy–Riemann equations. Its squared norm becomes the integral of \(|h(t)|^2 W(t)\), with
\[
  W(t)=\int_0^\pi e^{-2ty}dy=\frac{1-e^{-2\pi t}}{2t},\qquad W(0)=\pi .
\]
Equivalently the normalized fibers are spanned by \(e^{-ty}/\sqrt{W(t)}\). Multiplication by \(e^{i\alpha x}\phi(y)\) followed by projection shifts \(t\) to \(t+\alpha\) with coefficient
\[
 \frac{\int_0^\pi e^{-(2t+\alpha)y}\phi(y)\,dy}
      {\sqrt{W(t)W(t+\alpha)}} .
\]

I tried horizontal Fourier series of the following form, with both positive and negative frequencies and an exponential summability hypothesis for some \(a>\pi\).
\[
 \begin{split}
 f(x,y)&=\sum_{\alpha\in\mathbb Z} e^{i\alpha x+\alpha y}u_\alpha(y),\\
 g(x,y)&=\sum_{\beta\in\mathbb Z} e^{i\beta x-\beta y}v_\beta(y),\\
 &\sum_j e^{a|j|}(\|u_j\|_\infty+\|v_j\|_\infty)<\infty .
 \end{split}
\]
The series converge in the bounded-symbol norm. Let \(F_\alpha(r)=\int_0^\pi e^{-2ry}u_\alpha(y)\,dy\) and define \(G_\beta\) similarly from \(v_\beta\). The intermediate frequency in a two-step shift is \(r=t+\beta\). Removing the two common outside normalization factors gives, for each \(k\in\mathbb Z\),
\[
 \sum_{\beta\in\mathbb Z}
 \frac{F_{k-\beta}(t+\beta)G_\beta(t+\beta)}{W(t+\beta)}=0. \tag{1}
\]
To see necessity, restrict the input to an interval of length below one. Different total shifts then have disjoint output supports. The coefficients vanish almost everywhere and hence everywhere on the real axis by continuity. If both symbols have a largest horizontal frequency, its sum with the other largest frequency is attained just once. The entire functions in this one term cannot have identically zero product unless a symbol vanishes. The two-sided infinite series was intended to avoid that argument.

## 2. A necessary splitting of the vertical frequencies

The series in (1) is locally normally convergent away from its possible poles. For fixed \(k\) and \(t\) in a compact set the tail is dominated term by term by a constant times
\[
 (1+|\beta|) e^{2\pi|\beta|}\|u_{k-\beta}\|_\infty\|v_\beta\|_\infty .
\]
For large negative \(\beta\) this uses the exponential growth in the denominator to cancel half the exponential growth of the numerator. The assumed summability and \(2a>2\pi\) suffice. Each pole at \(t=-\beta+in\), \(n\in\mathbb Z\setminus\{0\}\), can come from exactly one term, and \(W'(in)=\pi/(in)\ne0\). Analytic continuation and the vanishing residue give
\[
  \widehat u_\alpha(n)\widehat v_\beta(n)=0
  \quad\text{for all }\alpha,\beta,\ n\ne0 ,
 \qquad
 \widehat u_\alpha(n)=\pi^{-1}\int_0^\pi u_\alpha(y)e^{-2iny}dy .
\]
Thus every nonzero vertical frequency is absent from one whole family. This alone is insufficient. Constant vertical functions pass the residue test.

For instance repeating the first half of each \(u\) and repeating the negative of the first half of each \(v\) produces factors \(1+e^{-\pi r}\) and \(1-e^{-\pi r}\) in their transforms. The residual sum of \(2(t+\beta)\) times the two first-half transforms is still required to vanish. Cancelling the poles did not cancel that sum.

## 3. Finite vertical frequencies cannot work

Suppose the vertical functions have their frequencies in a common finite set \(D\). The transform of \(e^{2iny}\) is \((1-e^{-2\pi r})/(2(r-in))\). In \(F_\alpha G_\beta/W\) repeated nonzero modes are excluded by the residues. For \(n\ne m\) use
\[
 \frac{r}{(r-in)(r-im)}
   =\frac{n}{n-m}\frac1{r-in}+\frac{m}{m-n}\frac1{r-im}.
\]
The double zero mode gives \(1/r\). Thus the quotient is the transform of a trigonometric polynomial \(H_{\alpha,\beta}\) on \(D\) with coefficients bounded by \(C_D\|u_\alpha\|_\infty\|v_\beta\|_\infty\).

By uniqueness of the Laplace transform, (1) says that
\(\sum_\beta e^{-2\beta y}H_{k-\beta,\beta}(y)=0\) on \(0<y<\pi\). This function is holomorphic on \(|\operatorname{Re}y|<a\). Translate \(y\) by \(i\pi j\) for \(0\le j<|D|\). The horizontal factors are unchanged and mode \(n\) acquires the factor \(e^{-2\pi nj}\). The resulting Vandermonde system separates all vertical modes. For each of them, evaluation on the imaginary axis and Fourier uniqueness separate the \(\beta\)'s. Every \(H_{\alpha,\beta}\) is zero, so every \(F_\alpha G_\beta\) vanishes identically. One symbol is zero.

## 4. A Volterra argument allowing infinitely many vertical frequencies

There is a stronger obstruction if only the first symbol has regularity at its lower support edge. Suppose all \(u_\alpha\) vanish below \(d\), where \(0\le d<\pi\). On \([d,\pi]\) suppose that for some integer \(m\ge0\) their \(C^{m+1}\) norms satisfy the same exponential summability condition. Suppose all derivatives of orders below \(m\) at \(d\) vanish, but some \(u_\alpha^{(m)}(d)\ne0\). Values at \(d\) are right limits. The \(v_\beta\)'s need only the original boundedness and summability condition.

Fix \(\alpha,\beta\). Extend \(u_\alpha,v_\beta\) by zero to the line and let \(C=u_\alpha*v_\beta\) be their ordinary convolution. The residue condition says that the periodic convolution \(C(s)+C(s+\pi)\) has only the zero mode. Continuity gives the constant \(C(\pi)\) for \(0\le s\le\pi\), since \(C(0)=0\). Consequently
\[
 F_\alpha(r)G_\beta(r)
  =(1-e^{-2\pi r})\int_0^\pi e^{-2rs}C(s)\,ds
      +e^{-2\pi r}C(\pi)W(r).
\]
On \([0,\pi]\) the function \(C\) is absolutely continuous, by the assumed regularity of the first factor to the right of \(d\). Integration by parts shows that \(F_\alpha G_\beta/W\) is the transform of \(C'\) on this interval. Write \(C_{\alpha,\beta}\) when displaying the indices.

The bound \(\|C'_{\alpha,\beta}\|_\infty\le(1+\pi)\|u_\alpha\|_{C^1[d,\pi]}\|v_\beta\|_\infty\) permits termwise transformation. For each \(k\), (1) becomes
\[
  \sum_{\beta} e^{-2\beta s} C'_{k-\beta,\beta}(s)=0
  \quad\text{for almost all }s\in(0,\pi).
\]
Choose a single null set for all \(k\). Write \(U(w,y)=\sum_\alpha e^{i\alpha w}u_\alpha(y)\) and \(V(w,y)=\sum_\beta e^{i\beta w}v_\beta(y)\). Set \(s=d+t\) and \(z=x+i\pi\) with \(x\) real. Multiply the last identity by \(e^{ik(z-2is)}\) and sum over \(k\). This is legitimate since both \(z\) and \(z-2is\) have imaginary part in \([-\pi,\pi]\). The derivative of the convolution yields
\[
  0=U(z-2i(d+t),d)V(z,t)
       +\int_0^t U_y(z-2i(d+t),d+t-y)V(z,y)\,dy . \tag{2}
\]
For \(m=0\) this already has a diagonal coefficient \(U(z-2i(d+t),d)\). For \(m>0\) the displayed first term vanishes identically. Take \(m\) distributional derivatives of (2) in \(t\). Until the last derivative, the diagonal terms vanish because all the lower edge derivatives are identically zero. The result in both cases is
\[
 \begin{split}
 0={}&\partial_y^m U(z-2i(d+t),d)V(z,t)\\
    &+\int_0^t
     \left[(\partial_y-2i\partial_w)^m U_y\right]
              (z-2i(d+t),d+t-y)V(z,y)\,dy .
 \end{split}
\]
The kernel is bounded by the exponential margin \(a-\pi>0\) and the smoothness hypothesis. The nonzero periodic holomorphic function \(w\mapsto\partial_y^m U(w,d)\) has only finitely many zeros in the compact rectangle \(0\le\operatorname{Re}w\le2\pi,\ |\operatorname{Im}w|\le\pi\). For all but finitely many \(x\) modulo \(2\pi\), the absolute value of the diagonal coefficient is therefore bounded below by a positive constant for \(0\le t\le\pi-d\). The inequality
\[
   |V(z,t)|\le C_x\int_0^t |V(z,y)|\,dy
\]
forces \(V(z,t)=0\) almost everywhere in this interval. Take a countable dense set of admissible \(x\)'s and use continuity in \(x\) off one common null set. All \(v_\beta\) vanish below \(\pi-d\).

Now every convolution \(C_{\alpha,\beta}\) vanishes on \([0,\pi]\), since its two factors have lower support bounds summing to \(\pi\). The transform identity above gives \(F_\alpha G_\beta=0\) identically for all pairs. Some \(F_\alpha\) is nonzero, so \(g=0\) almost everywhere.

## Remaining gap

The Volterra step needs a nonzero derivative of finite order at a fixed lower support edge. A bounded symbol can be flat there, have no edge derivative, or have no common horizontal period. The residue step itself uses discrete horizontal shifts and exponential decay. Passing to approximate symbols does not preserve the exact vanishing of the operator product. None of these calculations establishes an answer to the unrestricted disk problem.
