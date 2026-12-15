# A local price refinement of the spectral comparison

Let the original progression be \(a_0,a_0+d,\ldots,a_0+Ld\), where
\(a_0,d\) are positive integers, \(\gcd(a_0,d)=1\) and \(L\le N\).
Take the suffix of length \(n+1\) starting at \(a=a_0+(L-n)d\), where
\(n\le L\). Write \(X_i=a+id\) for \(0\le i\le n\), and set \(M=X_n\),
\(H=\log M\), \(x=a/M\) and \(s=\sqrt n\).

Suppose the original product is an \(\ell\)-th power. For squares take
\(j=2\) and \(n\ge34\). For \(\ell\ge3\) take \(j=3\) and \(n\ge9\).
If a prime \(p>N\) divides a suffix term, then \(p\nmid d\) by
coprimality. If it divided two distinct terms of the original progression,
it would divide a positive index difference at most \(L\le N\). Thus the
suffix term carries the entire positive valuation of the product at \(p\),
which is a multiple of \(\ell\). In particular its valuation is at least
\(j\). This is the only power condition used below. See
[SharpSuffix](../JSP546/SharpSuffix.lean) and
[OddHeight](../JSP546/OddHeight.lean).

## The local and global estimates

As in the spectral comparison for long progressions, the spectral input is
OpenAI's Lean theorem `OAI.NumberTheory.Beal.Spectral.inequality`. For this
variant put \(b=n/4\). Take the two rows
\[
 (a,d), \qquad (-2a-5bd,a/b+2d)
\]
scaled by a common multiple of \(4n\) tending to infinity, with two zero
dummy rows. Their unscaled Gram matrix is
\[
 E\begin{pmatrix}5b&-2\\ -2&1/b\end{pmatrix},
 \qquad E=((a+2bd)^2+(bd)^2)/b.
\]
The nonzero flags use the basis \((-i,1),(-1,0)\). The
limiting fee for this flag is
\[
 \sigma_i=\tfrac12\log V_i,\qquad V_i=b+(i-2b)^2/b.
\]
Since \(V_i\ge n/4>1\), the fee is positive. The integral padding and the limit of the spectral inequality are proved
in `SharpXi.lean`.

Let \(p\) be a prime in the suffix, \(m=\max_i v_p(X_i)\) and \(t\) any
index attaining it. The prime is active precisely when \(m\ge2\). Take the
band \([1,3s)\) and put
\[
 c_i=\tfrac13 e^{-\sigma_i/2}\sqrt{3s},\qquad
 w_p=c_t\sqrt{m^2-1}\log p/s
\]
for active primes. The cost parameters are \(m\log p,(m-1)\log p\).
In particular \(9c_i^4 V_i=n\), and \(1/2\le c_i\le1\). The cyclic
gain theorem after dilation gives
\[
 s(\psi_p-w_p\sigma_t)\ge2s w_p-\tfrac23 m\log p.
\]

Choose integers \(W_i\ge0\), put \(z_i=W_i/1000\), and require
\[
 z_i+2/3\le\begin{cases}
 \sqrt3 c_i &j=2,\\
 (2\sqrt8/3)c_i &j=3.
 \end{cases}
\]
Taking fourth powers gives an integer test. For active primes write \(r=m\) except when
\(j=3,m=2\), when we put \(r=1\). Then
\[
 z_t r\log p\le 2s w_p-\tfrac23 m\log p.
\]
The exceptional case follows from
\((2\sqrt3-2\sqrt8/3)c_t\ge2/3\). Also \(z_t\le2\), so for \(j=3\)
we have \((4/3)z_t r\log p\le 2s w_p\).

For each \(p\le N\) require the integer upper bound
\[
 D_p\ge \max_{0\le t\le n}
 \left(W_t+\sum_{0\le i\le n,i\ne t}W_i v_p(|i-t|)\right).
\]
Each nonpeak valuation is bounded by the valuation of the gap. The term
\(W_t\) pays for the peak when \(m=1\) or for a single unit at the peak
in the exceptional case. Thus
\[
 \sum_{p\text{ active}} z_t r\log p
 \ge \sum_{i=1}^n z_i\bigl(H-(1-x)\log(n/i)\bigr)
 - \sum_{p\le N}(D_p/1000)\log p.
\]
Here we used the concavity of the logarithm on
\(X_i/M=x+(1-x)i/n\).

## Closing the inequalities

Put \(A=.90\) for \(j=2,n\ge34\) and \(A=.77\) for \(j=3,n\ge9\).
The certificate requires the right side of the last display to be at
least
\[
 (2s-2/3)(H-A+x)
\]
for all \(H\ge H_0\), \(0\le x\le1\). Since both sides are affine, it
suffices to check the coefficient of \(H\) and the two endpoints at
\(H=H_0\). In the square case \(H_0=\log 10500\). In the odd case
take \(H_0\ge8\).

For stability, all flags on the same line together weigh at most \(H/s\),
since \(c_t\le1\) and the corresponding prime powers divide \(X_t\).
The inequalities just proved give the lower bound
\[
 \sum w_p\ge (1-1/(3s))(H-A+x)
 \begin{cases}1 &j=2,\\ 4/3 &j=3.\end{cases}
\]
This exceeds \(2(1-1/(3s))+2H/s\) for the stated ranges, by clearing
denominators and using \(s\ge5\) or \(s\ge3\), respectively, and \(H\ge8\).

Finally \(E\le 5(M+a)^2/(4n)\). With \(Q=3s\) and
\(\mathcal H(Q)=Q\log Q/(Q-1)-\log(Q-1)\), the limiting archimedean
bound divided by \(2(1-1/Q)\) is at most
\[
 H+x+\tfrac12\log(5/4)+\log 3+\mathcal H(Q)-\gamma-\log(2\pi)
 < H-A+x.
\]
Indeed \(\mathcal H(Q)<.25\) for \(Q\ge17\) and
\(\mathcal H(Q)<.4\) for \(Q\ge9\), while
\(\gamma+\log(2\pi)>2.404\). Multiplication by \(2s-2/3\)
contradicts the certified lower bound.
