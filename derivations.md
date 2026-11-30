# Sharp bounds for voltage-unbalance assessment

All ratios are dimensionless. A VUF of $0.02$ is 2%, and an absolute error of $0.0015$ is 0.15 percentage points. The first result concerns fundamental line-to-line phasors. The second concerns what a specified finite-window estimator measures. Section 3 combines the two when the reported LVUR is computed from that estimator's three line-voltage magnitudes.

## 1. Conversion between LVUR and VUF

Let $a=e^{2\pi i/3}$. Three line phasors sum to zero. Write them as $P(1,a^2,a)+Q(1,a,a^2)$, with $P\ne0$. A common scaling and rotation preserve both indices, so put $P=1$, $Q=u e^{i\phi}$. Assume $0<u=|Q/P|<1$. These are fundamental magnitudes. If starting with phase-to-neutral phasors, taking cyclic line differences multiplies the two sequence coefficients by factors of the same modulus and opposite phase offsets. Thus the ratio $u$ is preserved, while $\phi$ here refers to the **line** sequences.

The three magnitudes, in some order, are
$$
 m_k=\sqrt{1+u^2+2u\cos(\phi+2\pi k/3)},\qquad k=0,1,2 .
$$
Set $\bar m=(m_0+m_1+m_2)/3$ and $L=\max_k|m_k/\bar m-1|$. The unordered triple is invariant under $\phi\mapsto-\phi$ and $\phi\mapsto\phi+2\pi/3$. A fundamental sector is $0\le\phi\le\pi/3$.

### Lemma 1. A scale-free triangle invariant determines the ratio

For sides $x,y,z$ of the phasor triangle, set $S=x^2+y^2+z^2$, $\beta=(x^4+y^4+z^4)/S^2$ and denote the triangle area by $\Delta$. Then
$$
 H=\frac{4\sqrt3\,\Delta}{S}=\sqrt{3-6\beta}
   =\frac{1-u^2}{1+u^2},\qquad
 u=F(H):=\sqrt{\frac{1-H}{1+H}}.                                      \tag{1}
$$
Indeed, Heron's product gives $16\Delta^2=S^2-2(x^4+y^4+z^4)$. Writing $A=1+u^2$, the sums of the three shifted cosines and of their squares are $0$ and $3/2$ respectively, by $1+a+a^2=0$ applied at the first and second angular harmonics. Hence $S=3A$, $\sum m_k^4=3A^2+6u^2$ and $16\Delta^2=3(1-u^2)^2$. Taking the positive root proves (1). The triangle is strict throughout the stated domain. Equation (1) is the known magnitude-only VUF invariant.

Conversely, any three positive lengths satisfying the strict triangle inequalities can be realized by three oriented complex vectors summing to zero. Their two sequence coefficients follow by the invertible three-point Fourier transform. Complex conjugation interchanges the two sequence magnitudes, so one may choose the orientation with $|P|\ge|Q|$. Positive area rules out equality by the same Heron identity (or by the fact that equal sequence magnitudes make the three phasors collinear). The equal-sided case gives $u=0$. Thus every strict non-equilateral triangle used below realizes exactly the value $F(H)$. Without a sequence-dominance convention the magnitudes alone also admit the reciprocal ratio.

### Lemma 2. Extremal shapes at a fixed LVUR

Normalize by the mean so the side sum is 3. Choose one side attaining the largest absolute deviation and write the normalized sides, after a permutation, as
$$
  1+d,\quad 1-d/2+w/2,\quad 1-d/2-w/2,\qquad |d|=L,\quad 0\le w\le L. \tag{2}
$$
The other deviations are $(-d\pm w)/2$, whose largest absolute value is $(|d|+w)/2$, giving the stated range. Every side lies in $(0,3/2)$ by positivity and the triangle inequality. Consequently $0<L<1$ and $1-2d>0$. Direct substitution into Heron's product, whose three short factors are $3-2m_k$ for these normalized sides, gives
$$
 H^2=\frac{(1-2d)((1+d)^2-w^2)}{(1+d^2/2+w^2/6)^2}.                    \tag{3}
$$
At fixed $d$, increasing $w\ge0$ strictly decreases $H$ on the admissible interval because the positive numerator decreases and the positive denominator increases. At $w=0$, the numerator for $d=-L$ exceeds that for $d=L$ by $4L^3$, and the denominators coincide. Therefore the unique maximizing shape, up to permutations, has $d=-L,w=0$. Its invariant is
$$
 H_{\rm hi}(L)=\frac{(1-L)\sqrt{1+2L}}{1+L^2/2}.                       \tag{4}
$$

If $0<L<1/2$, both signs in (2) admit $w=L$. At that endpoint the sides are $1-L,1,1+L$ for either sign. They uniquely minimize $H$ up to permutations, and
$$
 H_{\rm lo}(L)=\frac{\sqrt{1-4L^2}}{1+2L^2/3}.                         \tag{5}
$$
If $1/2\le L<1$, the side $1+L$ is impossible, so $d=-L$. The largest remaining side is $1+L/2+w/2$. Strict triangularity now means $w<1-L$. As $w\uparrow1-L$, the area tends to zero. This infimum is excluded. In both regimes the $d=-L$ family alone traces every admissible $H$, by (3) and continuity.

### Theorem 3. Exact inverse interval from one LVUR reading

Define $u_-(L)=F(H_{\rm hi}(L))$ and, for $L<1/2$, $u_+(L)=F(H_{\rm lo}(L))$. Since $F$ is strictly decreasing on $[0,1]$, Lemmas 1 and 2 give precisely
$$
 \begin{cases}
 [u_-(L),\,u_+(L)],&0<L<1/2,\\
 [u_-(L),\,1),&1/2\le L<1 .
 \end{cases}                                                            \tag{6}
$$
Every included value is realizable. For numerical work the following forms avoid subtracting nearly equal numbers.
$$
 u_-(L)=\frac{L(2-L/2)}{1+L^2/2+(1-L)\sqrt{1+2L}},\qquad
 u_+(L)=\frac{L\sqrt{16/3+4L^2/9}}{1+2L^2/3+\sqrt{1-4L^2}}.
$$
These follow from $F(H)=\sqrt{1-H^2}/(1+H)$. If balance is included, $L=0$ corresponds exactly to $u=0$. Under $u<1$ no reading $L\ge1$ is possible.

### Theorem 4. Exact forward envelopes and all equality angles

For $s=\sqrt{1+u+u^2}$, set
$$
 U(u)=\frac{2(s-1+u)}{2s+1-u},\qquad g(u)=U(u)/u.                    \tag{7}
$$
At $\phi=\pi/3$ the sides are $s,s,1-u$, with $s^2-(1-u)^2=3u>0$. They realize the minimizing VUF shape for this $L$ in (6), so $u_-(U(u))=u$. The numerator of $H_{\rm hi}^2$ has derivative $-6L(1-L)<0$, and its denominator strictly increases. Thus $u_-(L)$ strictly increases from 0 to 1. Inverting $u_-(L)\le u$ gives $L\le U(u)$. Equality requires two equal larger sides. Equal cosines at two distinct offsets $120^\circ$ apart require their angles to be negatives of one another modulo $2\pi$. In the fundamental sector this happens only at 0 and $\pi/3$. At 0 the two equal sides are the smaller ones, since $(1+u)^2-(1-u+u^2)=3u>0$. Hence **all** maximizers are $\phi=\pi/3+2\pi k/3$, $k\in\mathbb Z$, and the angular maximum of $L/u$ is $g(u)$.

For the lower envelope let $h=(1-u^2)/(1+u^2)$, $b=4+4h^2/3$, $c=1-h^2=4u^2/(1+u^2)^2$, and $a_0=4h^2/9$. Then
$$
 D(u)=\sqrt{\frac{2c}{b+\sqrt{b^2+4a_0c}}},\qquad D(u)\le L\le U(u). \tag{8}
$$
Indeed (5) strictly decreases from 1 to 0 on $[0,1/2]$, so $u_+(L)$ strictly increases from 0 to 1. Its inverse is $D$. Squaring $H_{\rm lo}(L)=h$ gives $a_0 L^4+bL^2-c=0$, with the unique positive root in (8). For $L\ge1/2$, $L>D(u)$ automatically. Every $L$ between the envelopes is attained, since $\phi\mapsto L$ is continuous and both extremizing shapes are attained.

At a minimizing angle the median magnitude is the mean, and the sides are proportional to $1-D,1,1+D$. As $S=3(1+u^2)$, the squared median is $3(1+u^2)/(3+2D^2)$. On $0\le\phi\le\pi/3$ its cosine is $\cos(\phi-2\pi/3)$, which strictly increases from $-1/2$ to $1/2$. The other cosines bracket it there. Consequently the unique minimum in this sector is at
$$
 \phi_*(u)=\frac{2\pi}{3}-
 \arccos\!\left(-\frac{(1+u^2)D(u)^2}{u(3+2D(u)^2)}\right).           \tag{9}
$$
Existence follows from the triangle realization in Lemma 1. All minimizing angles are $\pm\phi_*(u)+2\pi k/3$.

Elementary global certificates, sharp to first order below and second order above at balance, are
$$
 \frac{\sqrt3}{2}\frac{u}{1+u^2}\ \le\ D(u)\ \le\ L\ \le\ U(u)\ \le\ u\!\left(1+\frac{u}{4}\right).                  \tag{10}
$$
At $l=D(u)$, equation (5) gives $1-h^2=[16l^2/3+4l^4/9]/(1+2l^2/3)^2\le16l^2/3$ (slack $20l^4/3+64l^6/27$), proving the lower bound. For the upper bound, $U(u)\le u(1+u/4)$ rearranges to $(2-2u-u^2/2)s\le(1-u)(2+u+u^2/4)$; this holds trivially when $2-2u-u^2/2\le0$, and when positive squaring leaves $\frac{3}{16}u^3(24-17u-10u^2-u^3)>0$ on $(0,1)$. Equation (8) gives $D(u)/u\to\sqrt3/2$ and (9) gives $\phi_*\to\pi/6$. In fact $D(u)/u$ decreases strictly to $1/2$ as $u\uparrow1$, because in (6) $u_+(l)/l$ has increasing numerator and decreasing denominator (derivative $4l/3-4l/\sqrt{1-4l^2}<0$), so $u_+(l)/l$ is strictly increasing on $(0,1/2)$ (`VUFBounds.uPlus_over_L_strictMono`).

### Theorem 5. Best universal upper multiplier

Write $k=(s-1)/u=(1+u)/(1+s)$. Squaring $s=1+ku$ gives $u=(2k-1)/(1-k^2)$. This maps $1/2<k<\sqrt3-1$ increasingly onto $(0,1)$. The derivative has numerator $2(1+k^2-k)>0$. Substitution into (7) yields
$$
 g=\frac{2(1+k)^2(1-k)}{(2-k)^2},\qquad
 \frac{dg}{dk}=\frac{2(1+k)(k^2-7k+4)}{(2-k)^3}.
$$
The quadratic decreases through zero once on this interval (its signs at $1/2$ and $\sqrt3-1$ are positive and negative). The supremum is therefore a maximum, with
$$
 k_*=\frac{7-\sqrt{33}}2,\qquad
 u_*=\frac{2k_*-1}{1-k_*^2}=0.421535165409\ldots,\qquad
 g_*=\frac{2(1+k_*)^2(1-k_*)}{(2-k_*)^2}=1.047547277980\ldots.         \tag{11}
$$
This multiplier is global. In the operating range $0<u\le0.05$, $g$ still increases and $D/u$ decreases. Evaluating the endpoints gives $0.86487531\le L/u\le1.01157315$ after outward rounding. Use (7)–(8) when the actual threshold is known.

## 2. What a fixed-frequency real-signal DFT measures

### Lemma 6. Exact sequence mixing for any real window

Let $f=f_0+\Delta f$, $T=N/f_0=M/f_s$, with positive integers $N,M$. Thus the analysis bin is exactly at $f_0$. Rounding the record length without preserving this equality requires using the actual frequency offsets in the kernel. Samples are at $n/f_s,\ 0\le n<M$. Assume common, real window weights $w_n$ with nonzero sum, simultaneous sampling, constant sequence coefficients over the record, and a single stationary fundamental unless a harmonic is explicitly included. Take the waveform in each channel to be $\Re[Z_j e^{2\pi i f n/f_s}]$, where $Z_j=P a^{-j}+Q a^j$. Normalizing the DFT by $2/\sum w_n$ recovers the complex peak phasors on a coherent rectangular record. Using RMS conventions on both channels gives the same ratio.

Define the normalized response in units of DFT bins by
$$
 W(x)=\frac{\sum_{n=0}^{M-1} w_n e^{2\pi i xn/M}}{\sum w_n},\qquad
 x=T\Delta f,\quad A=W(x),\quad B=W(-2N-x).
$$
Expansion of the real part yields the measured phasor $A Z_j+B\overline{Z_j}$ in phase $j$. Conjugating the spatial factors interchanges positive and negative sequences. Applying the sequence transform therefore gives **complex** channel values
$$
 \widehat P=AP+B\overline Q,\qquad \widehat Q=AQ+B\overline P.           \tag{12}
$$
For $A\ne0$ put $\rho=B/A=r e^{i\gamma}$. The balanced apparent VUF is exactly $r$. For $P=|P|e^{i\alpha}$, $Q=u|P|e^{i\beta_0}$, set $\psi=\alpha+\beta_0$. The measured ratio is
$$
 v=\frac{|u e^{i\psi}+\rho|}{|1+u\rho e^{-i\psi}|},\qquad
 v^2=\frac{u^2+r^2+2ur\cos(\psi-\gamma)}
           {1+u^2r^2+2ur\cos(\psi-\gamma)}.                             \tag{13}
$$
In the probe $\alpha=0,\beta_0=\phi$. For a general waveform, a relative sequence angle $\phi=\beta_0-\alpha$ must be supplemented by the positive-sequence phase at the record start, giving $\psi=2\alpha+\phi$.

### Theorem 7. Sharp worst-case interval and absolute error

For $0\le u,r<1$, (13) has a positive denominator. Its derivative with respect to the cosine is $2ur(1-u^2)(1-r^2)/(1+u^2r^2+2ur\cos(\psi-\gamma))^2$. The two attainable endpoints and the phase-independent error certificate are
$$
 \boxed{\ \frac{|u-r|}{1-ur}\ \le v\le\ \frac{u+r}{1+ur}\ },\qquad
 |v-u|\le r.                                                             \tag{14}
$$
For $ur>0$, opposition and alignment of the two numerator terms attain the lower and upper endpoints. The upper excess is $r(1-u^2)/(1+ur)\le r$. When $u\ge r$, the downward error is at most $r(1-u^2)/(1-ur)\le r$ since $u^2\ge ur$. When $u<r$, any downward error is at most $u<r$. Balance attains $r$, making this uniform additive budget exact. Equations (12)–(13) also cover out-of-band cases. For finite $r>1$ and $ur\ne1$, order the two endpoint magnitudes $|u-r|/|1-ur|$ and $(u+r)/(1+ur)$ by size. For $r=1,u<1$, $v=1$. If $ur=1$ an opposed phase nulls the positive channel. If $A=0,\ B\ne0$, (12) gives $v=1/u$ for $u>0$, and a zero positive channel at balance. If $A=B=0$ there is no ratio.

### Corollary 8. Rectangular window and synchronization budget

Summing the geometric series gives
$$
 R_M(y)=e^{i\pi y(M-1)/M}\frac{\sin(\pi y)}{M\sin(\pi y/M)}.
$$
Use the finite-sum value at removable singularities. The numerator magnitudes at $x$ and $-2N-x$ coincide because $2N$ is an integer. Away from main-channel nulls and sampled-frequency singularities this gives
$$
 r_{\rm rect}=
 \left|\frac{\sin(\pi\Delta f/f_s)}{\sin(\pi(2f_0+\Delta f)/f_s)}\right|. \tag{15}
$$
At $\Delta f=0$, this extends to zero when the image is not a sampled alias of the analysis bin. A nonzero integer-bin offset can null **both** channels. A canceled formula cannot assign a measured VUF to such a record. At fixed $f_s,f_0,\Delta f$, independence from $N$ is exact wherever the ratio is defined. The small-detuning slope in $|\Delta f|$ is $\pi/[f_s|\sin(2\pi f_0/f_s)|]$, which tends to $1/(2f_0)$ at high sample rate. For a continuous-time rectangular record the exact ratio is $|\Delta f/(2f_0+\Delta f)|$ wherever the main response is nonzero, by the same sinc cancellation.

For a two-sided tolerance $|\Delta f|\le d$ near nominal set $C=2\pi f_0/f_s$ and $t=\pi d/f_s$, assuming $0<t<C$ and $C+t<\pi/2$. The worst sign is negative, since $\sin(C-t)<\sin(C+t)$, and $\sin t/\sin(C-t)$ increases with $t$ (derivative $\sin C/\sin^2(C-t)>0$). To keep this contribution within $\epsilon$ **for every** $u<1$, choose
$$
 d\le d_\epsilon=\frac{f_s}{\pi}
 \arctan\frac{\epsilon\sin C}{1+\epsilon\cos C}.                         \tag{16}
$$
This follows by isolating $\tan t$ and is necessary as well as sufficient if all records in the band have nonzero main response. Also keep the band inside the first main-channel null, $Td<1$, when guaranteeing availability. For $f_0=50$ Hz, $f_s=12800$ Hz, $N=10$, $\epsilon=0.0015$, the limit is $0.14976037$ Hz. At $|\Delta f|\le0.5$ Hz the exact worst case is $0.50256251$ percentage points. These allocate an example absolute uncertainty budget to frequency mismatch alone. Instrument class, tracking, aggregation and other error sources require their own specifications.

### Corollary 9. Periodic and symmetric Hann windows

Both windows can be written as $w_n=(1-\cos(2\pi n/D))/2$. Use $D=M$ for the periodic Hann and $D=M-1$ for the symmetric Hann used by the probe. Assume $D\ge3$. Their sums are $D/2$. The symmetric window includes the final zero. Expanding the cosine in exponentials gives
$$
 W_D(y)=\frac{M}{D}\left[R_M(y)-\frac12 R_M(y+M/D)-\frac12 R_M(y-M/D)\right].
                                                                            \tag{17}
$$
Equations (12)–(14) apply unchanged with $r=|W_D(-2N-x)/W_D(x)|$. The periodic Hann at integer bin offsets vanishes except at $0,\pm1\bmod M$, by DFT orthogonality. The symmetric Hann generally has nonzero response at the image even at nominal frequency.

An analytic bound over an entire detuning band follows from a factored response. Put $t=\pi y/M$, $b=\pi/D$, $z=e^{2it}$, $c=\cos(2b)$. Sum over $0,\ldots,D-1$ (the possible final zero adds nothing). The three geometric sums have common numerator $1-z^D$. Their rational combination has numerator $(1-2cz+z^2)-(1-z)(1-cz)=(1-c)z(1+z)$, giving
$$
 |W_D(y)|=\frac{|\sin(Dt)\cos t|\sin^2 b}
 {D|\sin t\,\sin(t-b)\,\sin(t+b)|}.                                     \tag{18}
$$
Equation (17) supplies the removable limits. For $M=2560,N=10,|\Delta f|\le0.5$ Hz, $|x|\le0.1$. Centering the main-response sum at the record midpoint bounds its real projection below by $\cos(0.1\pi)$, since all positive-weight phasors lie within that angular distance of the center. For the image put $t_0=\pi(20-0.1)/M$. All three positive sine arguments in the absolute denominator of (18) stay in the increasing first quadrant. Thus throughout the band
$$
 r\le\frac{\sin^2 b}
 {D\sin t_0\,\sin(t_0-b)\,\sin(t_0+b)\cos(0.1\pi)}.
$$
This upper bound is $4.25905\times10^{-5}$ (rounded up) for the periodic Hann and $4.26405\times10^{-5}$ for the symmetric Hann, both below 0.00427 percentage points. Thus ±0.5 Hz already suffices for the example 0.15-point budget with either window. At $+0.2$ Hz the symmetric-Hann ratio is $4.00944\times10^{-6}$, versus $1.99621\times10^{-3}$ for the rectangle, a factor of 497.88. At $-0.2$ Hz that factor is 333.13. At zero detuning the symmetric window gives $9.80062\times10^{-7}$ in ratio units. A single suppression factor cannot specify the window.

### Proposition 10. A fifth harmonic leaks into both measured channels

Take a stationary negative-sequence fifth with phasors $J a^j$ at frequency $5f$, superposed on the fundamental. Apply the real-signal expansion in Lemma 6 at this frequency. Its additions to the measured negative and positive channels are respectively
$$
 C_5 J,\quad B_5\overline J,\qquad
 C_5=W((5f-f_0)T),\quad B_5=W(-(5f+f_0)T).                              \tag{19}
$$
For a coherent rectangle the offsets $4N,-6N$ give exact zeros unless congruent to 0 modulo $M$. For a periodic Hann exclude its neighboring nonzero bins as well. Under mismatch the offsets need not be integers and either term can be nonzero. At the sample rates in the examples the fifth is well below Nyquist. This contamination is finite-window spectral leakage. A literal sampled alias occurs when an offset is congruent to 0 modulo $M$, in which case the kernel gives unit response.

Let $j=|J|/|P|$, $e_-=j|C_5/A|$, $e_+=j|B_5/A|$. The triangle and reverse triangle inequalities applied to (12) and (19) give the conservative enclosure
$$
 \frac{\max(0,|u-r|-e_-)}{1+ur+e_+}
 \ \le v_{\rm with\,5th}\le\
 \frac{u+r+e_-}{1-ur-e_+},\qquad 1-ur-e_+>0.                            \tag{20}
$$
Here $A\ne0, r<1$. For example, with the 10-cycle rectangle at $-0.5$ Hz, $|C_5/A|=0.00819579$, $|B_5/A|=0.00544361$. A 5%-amplitude fifth can add $0.04098$ percentage points to the negative-channel amplitude relative to $|AP|$, before accounting for the denominator. Equation (20) includes both effects. Multiple specified harmonics can be bounded by summing their per-channel amplitude budgets since the estimator is linear.

## 3. A single certificate for a measured LVUR

### Corollary 11. Sharp composition for an LVUR computed from the DFT line magnitudes

Suppose the fundamental-only model of Lemma 6 holds, $A\ne0$, $r<1$, and the absolute phase at record start is unknown. Let $L_m$ be formed from the **three measured line phasors of this same DFT**. Write $[p,q]$ for their attainable measured VUF interval in (6), using $q=1$ as an open cap where appropriate. Set $v_0=\min(q,\max(p,r))$. Allowing true balance, the exact true-VUF interval has endpoints
$$
 \frac{|v_0-r|}{1-v_0r},\qquad \frac{q+r}{1+qr}.                        \tag{21}
$$
The upper endpoint is open when $q=1$. For strictly unbalanced inputs exclude zero. For $L_m=0$ use $p=q=0$, giving $u=r$.

Indeed the two-channel map has positive determinant $K=|A|^2-|B|^2$ and the following inverse.
$$
 P=(\bar A\widehat P-B\overline{\widehat Q})/K,\qquad
 Q=(\bar A\widehat Q-B\overline{\widehat P})/K.
$$
It has the same form as (12) with mixing ratio of modulus $r$. At each feasible measured ratio $v$, multiply the measured triangle by a common unit phasor. This preserves $L_m,v$ and lets the sum of measured sequence phases range over the full circle. Thus both endpoints of (14), with $v$ in place of $u$, are attainable in the inverse problem. The upper endpoint increases with $v$. The lower one decreases up to $r$ then increases, by differentiation on either side. Their extrema over $[p,q]$ give (21). There are no interior gaps because the negative-singleton triangle family of Lemma 2 and its common rotation vary continuously over a connected parameter set. Its sequence ordering can be fixed continuously by one choice of orientation, since the triangles have positive area.

At measured $L_m=2\%$, (6) alone gives measured VUF between $1.990390\%$ and $2.310056\%$. For the 10-cycle rectangle with $\Delta f=+0.2$ Hz, (21) gives **true VUF between $1.790841\%$ and $2.509561\%$**. The distinction matters when the available historical record is only a scalar LVUR. If all three fundamental magnitudes are retained, (1) already determines their VUF exactly under the sequence-dominance assumption. A broadband RMS logger with appreciable harmonics, a different window, or separately timed measurements needs its own measurement model.

## Verified rational enclosures for Theorem 3

At LVUR 5% and 20%, Equation (6) gives exact upper VUF endpoints of 5.78378003…% and 23.80885689…%, which round outward to **5.7838%** and **23.8089%** at four decimal places. The Lean theorems `VUFBounds.five_percent_reading` and `VUFBounds.twenty_percent_reading` enclose the exact upper endpoints in $[5.78378003,5.78378004]$% and $[23.80885689,23.80885690]$%, respectively.
