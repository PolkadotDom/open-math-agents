# Two limits for reciprocal prime series

Let $p_0,p_1,\ldots$ be the increasing primes in the indicated residue class. Define $b_n$ by the formal identity $\left(\sum_{n\ge0}p_n z^n\right)\left(\sum_{n\ge0}b_n z^n\right)=1$. Then $b_{n+1}/b_n$ converges, with the following rigorous bounds on its limit $L$.

| Progression | Interval containing $L$ | Left to Solve statement |
| --- | --- | --- |
| $3\pmod4$ | $(-1.370819406,-1.370819405)$ | [A225128](https://lefttosolve.com/p/oeis-a225128) |
| $5\pmod6$ | $(-1.24067,-1.24066)$ | [A225130](https://lefttosolve.com/p/oeis-a225130) |

The two OEIS sequences record the reduced numerators of $b_n$. Their consecutive-term ratios also converge, with respective limits $3L$ and $5L$. Leshner previously excluded the literal OEIS guesses for the numerator ratios and left the existence of the limits open. [OEIS A225128](https://oeis.org/A225128), [OEIS A225130](https://oeis.org/A225130), [Leshner’s proof](https://github.com/lefttosolve2/open-math-agents/pull/51288)

## Proof

Write $G(z)=\sum_{j\ge0}p_jz^j$. We first establish an elementary coefficient bound for $q=4,6$ and $a=q-1$,

$$p_n\le 200(n+1)^2(11/10)^n.$$

The class contains infinitely many primes, since $q p_0\cdots p_{n-1}-1$ is coprime to the listed primes and has a prime factor equal to $-1\bmod q$. Such a factor exists because the only invertible classes modulo either modulus are $1$ and $-1$.

For $n\ge1$ put $m=\lceil n/8\rceil$, $D=\prod_{i<m}(1-1/p_i)$, and consider the integers $qt+a$ for $1\le t\le T$. For each subset of the first $m$ primes, divisibility by their product restricts $t$ to a single class modulo that product. The count differs from its expected value by at most one. Inclusion–exclusion therefore counts $TD$ integers avoiding all $m$ primes, with absolute error at most $2^m$. If an additional prime $p_j$ with $m\le j<n$ must divide $qt+a$, the identical argument with this extra congruence gives $TD/p_j$, again with error at most $2^m$.

The ordering of the primes gives $p_i\ge4i+3\ge i+2$, hence $D\ge1/(m+1)$. Also $n\le8m$. Each index interval $[m,2m)$, $[2m,4m)$, $[4m,8m)$ contributes at most $1/4$ to $\sum 1/p_j$, since for $j\ge k$ one has $p_j\ge4k$. Applying the union bound for the additional divisibility conditions, the number avoiding all $n$ primes is at least

$$TD\left(1-\sum_{j=m}^{n-1}1/p_j\right)-(n+1)2^m\ge\frac{T}{4(m+1)}-(n+1)2^m.$$

This is positive for $T=8(n+1)^2 2^m$. Choose one surviving $qt+a$. It has a prime factor $-1\bmod q$, and all the first $n$ such primes were excluded. Thus $p_n\le qT+a$. The claimed bound follows from $q\le6$, $a\le5$ and $2^m\le2(11/10)^n$, since $(11/10)^8>2$. The case $n=0$ follows from $p_0\in\{3,5\}$. In particular, $G$ is holomorphic for $|z|<10/11$.

In each case we certify that $G$ has exactly one zero in $|z|<R$, counting multiplicity, and enclose it on the negative real axis. The following parameters are rational numbers with the displayed decimal expansions.

| $q$ | $R$ | $\alpha$ | $d$ | $M$ |
| --- | --- | --- | ---: | ---: |
| 4 | 0.74 | $-1.370819405853844513944722585608$ | 160 | 450 |
| 6 | 0.814 | $-1.240664193597985255655427862306$ | 300 | 580 |

Set $P(z)=\sum_{j=0}^{M-1}p_jz^j$, and let $V$ be the degree-$d$ truncation of $(1-\alpha z)/P(z)$ at zero. For any polynomial $F=\sum f_jz^j$ put $\|F\|_R=\sum |f_j|R^j$. For $|z|\le R$ the coefficient bound gives

$$|G(z)-P(z)|\le T=\frac{200(M+1)^2(11R/10)^M}{1-(11R/10)((M+2)/(M+1))^2}.$$

The denominator is positive in both cases. This estimates the first omitted term and bounds each ratio of successive majorant terms by $(11R/10)((M+2)/(M+1))^2$.

Let $u<v$ be the reciprocals, in increasing order, of the two endpoints of the proposed interval for $L$. Exact rational arithmetic gives the strict inequalities below, with $E=\|VP-(1-\alpha z)\|_R+T\|V\|_R$.

| $q$ | Upper bound for $E$ | Lower bound for $\lvert\alpha\rvert R-1$ | Upper bound for $P(u)$ | Lower bound for $P(v)$ | Upper bound for $T$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | $0.011$ | $0.014$ | $-2\cdot10^{-9}$ | $4\cdot10^{-10}$ | $10^{-30}$ |
| 6 | $0.002$ | $0.009$ | $-3\cdot10^{-5}$ | $4\cdot10^{-5}$ | $10^{-17}$ |

The accompanying [exact certificate](certify_prime_ratios.py) enumerates the first $M$ primes in the class by trial division. It computes $V$ by coefficient comparison, then computes $E$, $T$ and both endpoint evaluations using rational arithmetic. In particular, $-R<u<v<0$ and $G(u)<0<G(v)$. Thus $G$ has a real zero $r\in(u,v)$.

On $|z|=R$ we have $|VG-(1-\alpha z)|\le E<|\alpha|R-1\le |1-\alpha z|$. Rouché’s theorem gives $VG$ exactly one zero inside the circle, counted with multiplicity, since $1-\alpha z$ has one. The real zero $r$ therefore accounts for the entire zero count. In particular, $G'(r)\ne0$ and every other zero of $G$ lies outside this circle.

Subtract the simple pole from $1/G$. The function $H(z)=1/G(z)-1/(G'(r)(z-r))$ extends holomorphically across $r$ to $|z|<R$. For any fixed $|r|<s<R$, Cauchy’s coefficient estimate yields

$$b_n=-\frac{r^{-n-1}}{G'(r)}+O(s^{-n}).$$

Consequently $b_n$ is eventually nonzero and $b_{n+1}/b_n\to1/r$. The verified enclosure for $r$ gives the claimed open interval for $1/r$.

For the numerator statement put $p=p_0$ and $c_n=p^{n+1}b_n$. Then $c_0=1$ and the reciprocal identity gives $c_n=-\sum_{j=1}^np_jp^{j-1}c_{n-j}$. By induction $c_n$ is an integer congruent to $(-p_1)^n\bmod p$. Since $p\ne p_1$, this proves that $b_n$ has reduced numerator $c_n$ and positive denominator $p^{n+1}$. It follows that $c_{n+1}/c_n=p\,b_{n+1}/b_n\to p/r$, as claimed.
