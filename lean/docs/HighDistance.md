## Six terms suffice for the distance sieve

Let \(5\le n\le10\), let \(5\le\ell\le31\) be prime, and let
\(X_i=a+id\) be a primitive progression with positive initial term and positive
difference. Assume that \(\prod_{i=0}^nX_i\) is an \(\ell\)-th power. Put
\(M=X_n\), and let \(B=2^{129}\) for \(\ell=5\) and \(B=2^{86}\) otherwise.

We prove \(M\ge B\) under either one of the following assumptions on the
first six terms.

* All six are \(\ell\)-th powers.
* There is an index \(j\in\{0,\ldots,n\}\) such that for
  \(0\le i\le5\), \(i\ne j\), the number \(X_i\) is \(|i-j|\) times
  an \(\ell\)-th power. No restriction is imposed at \(j\).

For the first condition with \(\ell\ge17\), write \(X_4=x^\ell\),
\(X_5=y^\ell\). If \(M<B\) then \(x\le33\) since \(34^{17}>2^{86}\).
Hence \(y/x\ge34/33\) and \((y/x)^\ell>5/4\), contradicting
\(4X_5<5X_4\).

For all remaining cases choose a prime \(q>10\) with \(\ell\mid q-1\).
Write \(c_i=1\) in the first case, \(c_i=|i-j|\) in the second. Test the
\(q+1\) representatives \((z,t)=(1,0),(0,1),\ldots,(q-1,1)\) of
\(\mathbf P^1(\mathbf F_q)\). Keep a representative if the nonzero entries of
\[
 \left(\big(c_i^{\ell-1}(z+it)\big)^{(q-1)/\ell}\right)_{i=0}^5
\]
all agree. The representative of \((a:d)\) passes this test. Indeed if
\((z,t)=u(a,d)\), every nonzero entry is \(u^{(q-1)/\ell}\) by Fermat's
theorem. In the second case, if \(j\le5\), the entry with \(i=j\) vanishes automatically.

The table lists primes for which every surviving representative has \(t=0\)
in the first case or \(z+jt=0\) in the second. The latter column holds
simultaneously for all eleven possible indices.

| \(\ell\) | All six terms are powers | Coefficients \(\lvert i-j\rvert\) |
|---|---|---|
| 5 | 11,31,41,61,71,101,131,151,181,191,211,241,251,271,281,311,331,401,421 | 11,31,41,61,71 |
| 7 | 29,43,71,113,127,197,211,239,281,337,379,421 | 29,43,71 |
| 11 | 23,67,89,199,331,353,397,419,463,617,661 | 23,67 |
| 13 | 53,79,131,157,313,443,521,547,599,677,859 | 53,79 |
| 17 | by the ratio bound | 103 |
| 19 | by the ratio bound | 191 |
| 23 | by the ratio bound | 47 |
| 29 | by the ratio bound | 59 |
| 31 | by the ratio bound | 311 |

Thus in the first case the product of the listed primes divides \(d\).
In the second each listed prime divides \(X_j\) and no other term, since
a common prime divisor must divide the index difference. The perfect-power
hypothesis gives \(q^\ell\mid X_j\). The product of the primes in the first
column, respectively the \(\ell\)-th power of the product in the second,
is at least \(B\). This proves the claim. The finite checks and their application
are formalized in `DistanceChecks` and `HighDistance`.
