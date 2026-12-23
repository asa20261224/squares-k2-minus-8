# s(k² − 8) = k for every integer k ≥ 24: certificates and proof

**Status.** Computer-assisted and not peer reviewed. The certificates of section 3 have been checked in two ways:

- **Lean 4** (`lean/`, section 7). The whole theorem is proved in Lean. The finite computations in it run as compiled programs (`native_decide`). For these the Lean compiler has to be trusted, in addition to Lean's kernel.
- **C** (`exact/`, sections 4 to 6). A checker in exact integer arithmetic. It rests on a lemma and on inequalities that are proved by hand in this document.

The two use the same certificates and symmetries, but different coordinates and different inequalities for the covering condition.

## 1. Statement

For a positive integer $`n`$ let $`s(n)`$ be the side of the smallest square that contains $`n`$ unit squares with disjoint interiors. The unit squares may be rotated.

**Theorem (computer-assisted).** $`s(k^2-8)=k`$ for every integer $`k\ge 24`$.

Since $`s`$ is non-decreasing and $`s(k^2)\le k`$, it follows that $`s(n)=k`$ whenever $`k\ge 24`$ and $`k^2-8\le n\le k^2`$. The first cases are $`s(568)=24`$, $`s(617)=25`$ and $`s(668)=26`$.

## 2. The covering argument

Write $`C_K=(0,K)^2`$ for the open container.

**Lemma 1.** Let $`\mu`$ be a non-negative measure on $`C_K`$ with $`\mu(Q)\ge 1`$ for every closed unit square $`Q\subset C_K`$, in every position and direction. If $`\mu(C_K)\lt N`$, then $`s(N)\ge K`$.

This lemma is formally verified: in Lean for the measures used here (`lean/SqCover/Lower.lean`) and in Coq for any measure (`coq/Packing.v`).

*Proof.* Suppose that $`N`$ unit squares with disjoint interiors lie in a square of side $`S\lt K`$. Choose $`\lambda`$ with $`1\lt\lambda\lt K/S`$, enlarge the packing by the factor $`\lambda`$ and translate it into $`C_K`$. Inside each enlarged square take the concentric closed unit square with the same direction. It lies in the interior of the enlarged square, so these $`N`$ closed unit squares $`Q_1,\dots,Q_N`$ are pairwise disjoint subsets of $`C_K`$. Hence $`N\le\sum\mu(Q_i)\le\mu(C_K)\lt N`$, a contradiction. ∎

The $`K\times K`$ grid gives $`s(K^2-8)\le K`$. So it is enough to give, for every $`K\ge 24`$, such a measure with total mass less than $`K^2-8`$.

## 3. The certificates

### 3.1 Form of the measures

Each measure is the sum of two parts:

- an area density, constant on every cell of the square grid of side $`1/12`$;
- a line density on the lines $`x=I`$ and $`y=I`$ ($`I=1,\dots,K-1`$), constant on every piece of length $`1/12`$ between grid points.

All densities are non-negative integers divided by $`2^{32}`$. The measures are invariant under the eight symmetries of the container. Total masses are computed in exact integer arithmetic.

| File | K | K² − total mass |
|---|---|---|
| `k24_k25/cover_k24.txt` | 24 | 4950900578776 / 618475290624 = 8.005009502935… |
| `k24_k25/cover_k25.txt` | 25 | 4948978405404 / 618475290624 = 8.001901580273… |
| `k26_and_up/cover_c8.txt` | every K ≥ 26 | 4950281786640 / 618475290624 = 8.004008990634… |

![Certificate measure for k = 24](measure_k24_en.png)

Figure 1. The measure for k = 24 in the lower-left quarter of the container. Blue: area density. Orange: density on the integer lines, drawn as line width. The rest follows by symmetry.

By symmetry it is enough to check squares $`Q`$ whose centre lies in the lower-left quarter and whose tilt lies between 0° and 45°. For $`K=24`$ and $`K=25`$ this is done for the whole quarter (section 5).

### 3.2 One certificate for every K ≥ 26

Divide $`C_K`$ into unit blocks. Block $`(i,j)=[i,i+1]\times[j,j+1]`$ belongs to the class $`(a,b)`$ with

```math
a=\min(i,\;K-1-i,\;12),\qquad b=\min(j,\;K-1-j,\;12).
```

Up to the reflections of the container, the area density inside a block depends only on its class, and the density of the line $`x=I`$ inside row $`j`$ depends only on $`\min(I,K-I,12)`$ and $`b`$. The lines $`y=I`$ follow by the diagonal symmetry. Blocks with $`a=12`$ are mirror symmetric in $`x`$, so for $`12\le x\le K-12`$ the measure has period 1 in $`x`$. The same holds in $`y`$. For $`a=b=12`$ the density is 1 and there are no lines.

**Finitely many start blocks.** The bounding box of a unit square has side at most $`\sqrt2`$. If the centre of $`Q`$ lies in the lower-left quarter and $`K\ge 26`$, then $`Q`$ lies in $`x,y\le (K+\sqrt2)/2\le K-12`$, where the classes are simply $`\min(i,12)`$ and $`\min(j,12)`$. After a translation by whole units inside the periodic range, the lower left corner of the bounding box lies in a block $`(i,j)`$ with $`0\le i,j\le 12`$. For $`i=j=12`$ the density is 1 on all of $`Q`$ and $`\mu(Q)=1`$. The other 168 start blocks, with tilts from 0° to 45°, form a finite list of cases that does not depend on $`K`$.

**Mass.** For $`K\ge 26`$ the number of blocks of each class is a polynomial in $`K`$ of degree at most 2. Hence so is $`K^2-\mu(C_K)`$. The checker computes it exactly for four consecutive values of $`K`$ and always finds the value in the table. So it is constant.

**Row equalities.** In the strip $`12\le x\le K-12`$ along the bottom wall, let row $`j`$ be the part $`j\lt y\lt j+1`$ ($`0\le j\le 11`$). Let $`a_j`$ and $`V_j`$ be the masses per unit length of the area density and of the vertical lines in row $`j`$, let $`\Lambda_j`$ be the mass per unit length of the line $`y=j`$, and put $`\Lambda_{12}=0`$. The certificate satisfies exactly

```math
a_j+V_j+\Lambda_{j+1}=1\qquad(0\le j\le 11). \tag{1}
```

This is what removes the term linear in $`K`$ from the mass. It also means that axis-parallel squares in the strip have no slack: for $`Q=[x_0,x_0+1]\times[j+\delta,j+1+\delta]`$ the value $`\mu(Q)`$ tends to 1 as $`\delta\to 0^+`$. Section 4 treats a neighbourhood of these positions by hand.

## 4. The edge lemma

### 4.1 Notation

Let $`\nu`$ be the strip pattern continued with period 1 in $`x`$ to the half-plane $`y\gt 0`$. For $`y\gt 12`$ the density is 1 and there are no lines. All functions of $`x`$ below have period 1.

- $`b_j(x)`$: area density on the lowest cells of row $`j`$, that is for $`j\lt y\lt j+\tfrac1{12}`$. $`\bar b_j`$: its mean. $`M_j(x)=\int_0^1\zeta\,b_j(x+\zeta)\,d\zeta`$.
- $`T_j`$: density of the vertical lines $`x\in\mathbb Z`$ for $`j\lt y\lt j+\tfrac1{12}`$.
- $`S_j(x)`$: density of the line $`y=j`$ ($`1\le j\le 11`$).
- $`b_{12}=1`$, $`T_{12}=0`$, $`S_{12}=0`$.
- $`B\ge 1`$, $`T`$ and $`S`$: upper bounds for the area density, the density of the vertical lines and the density of the horizontal lines in the strip.

We have $`M_j'=b_j-\bar b_j`$. So $`\lvert M_j'\rvert\le B`$, $`M_j`$ is linear on every cell, and $`0\le M_j\le B/2`$.

For a unit square $`Q`$ with tilt $`\theta`$ (in radians) let $`(x_0,y_0)`$ be the lower left corner of its bounding box and write $`s=\sin\theta`$, $`c=\cos\theta`$, $`t=\tan\theta`$. The vertices are

```math
A_1=(x_0,\,y_0+c),\quad A_2=(x_0+s,\,y_0),\quad A_3=(x_0+s+c,\,y_0+s),\quad A_4=(x_0+c,\,y_0+s+c).
```

Put $`\alpha=(1-c)/t=sc/(1+c)`$. Then $`0\le\alpha\le s/2\le t/2`$. We also use $`1-c\le t^2/2`$.

### 4.2 Statement

For $`0\le j\le 11`$ and $`0\le k\le 11`$ let $`S^-`$ and $`S^+`$ be the values of $`S_{j+1}`$ just to the left and just to the right of $`x=k/12`$, and put

```math
R_j(k)=M_{j+1}(\tfrac k{12})-M_j(\tfrac k{12})+(1-\tfrac k{12})(T_{j+1}-T_j)\quad(k\ge1),\qquad R_j(0)=M_{j+1}(0)-M_j(0)-T_j .
```

Assume that there are $`\kappa,\sigma\in(0,\tfrac12)`$ and $`0\lt t_1\le 2^{-10}`$ such that, with $`\tau=\tan t_1`$,

- **(C1)** $`\bar b_{j+1}-\bar b_j+T_{j+1}-T_j\ge 0`$ for $`0\le j\le 11`$;
- **(C2)** $`R_j(k)+\min\left(-\tfrac{S^-}2,\,-\tfrac{S^+}2,\,\tfrac{S^+}2-S^-,\,\tfrac{S^-}2-S^+\right)\ge\kappa`$ for $`0\le j\le 11`$ and $`0\le k\le 11`$;
- **(C3)** $`S_j(x)-S_{j+1}(x)\ge\sigma`$ for $`1\le j\le 11`$ and all $`x`$;
- **(C4)** $`(8B+3T+1)\tau\le\kappa`$, $`\;4(2B+T+S)\tau\le\sigma`$, $`\;\tau+2\tau(\tfrac B2+T+S+1)/\sigma\le\tfrac{0.99}{12}`$, $`\;2(\tau+t_1)(2B+2T+S+1)\le\sigma`$.

**Lemma 2.** Assume (1) and (C1)–(C4). Let $`Q`$ have tilt $`0\le\theta\le t_1`$ and $`y_0=j+\delta`$ with $`0\le j\le 11`$ and $`\lvert\delta\rvert\le t_1`$, and let $`\delta\gt 0`$ if $`j=0`$. Then $`\nu(Q)\ge 1`$.

For `cover_c8.txt` the checker `verify_exact.c` confirms (C1)–(C4) in integer arithmetic. The constants are $`\kappa=2.045\cdot10^{-3}`$, $`\sigma=1.910\cdot10^{-3}`$, $`B=5.71`$, $`T=1.18`$, $`S=0.05`$ (rounded), and (C4) holds for $`t_1=2^{-16}\approx1.526\cdot10^{-5}`$, the value that is used; the third inequality is the tightest, with its left side at 98.5 percent of the right side.

### 4.3 Slices

*The case θ = 0.* If $`\delta\ge0`$, then $`\nu(Q)\ge a_j+V_j+\Lambda_{j+1}+\delta(\bar b_{j+1}-\bar b_j+T_{j+1}-T_j)\ge1`$ by (1) and (C1). If $`\delta\lt0`$, then $`Q`$ contains a full period of the line $`y=j`$, and $`\nu(Q)\ge a_j+V_j+\Lambda_j-\lvert\delta\rvert(B+T)\ge1+\sigma-t_1(B+T)\ge1`$ by (C3) and (C4). From now on $`\theta\gt0`$.

*Slices of Q.* The horizontal slice of $`Q`$ at height $`\eta`$ above its lowest vertex has length $`\eta/(sc)`$ for $`0\le\eta\le s`$ and $`1/c`$ for $`s\le\eta\le c`$; near the highest vertex it is the same by symmetry. So its length is at least 1 for $`sc\le\eta\le s+c-sc`$. An interval of length at least 1 contains an integer, and the integral of a non-negative function of period 1 over it is at least the integral over one period. Compared with full periods, $`Q`$ therefore loses mass only near its lowest and its highest vertex:

- **(a)** At height $`\eta\le sc`$ the slice is $`[x_0+s-\eta t,\;x_0+s+\eta/t]`$. The missing part of a period is contained in the points $`x_0+s+\zeta`$ with $`0\le\zeta\le1`$ and $`\eta\lt\zeta t`$.
- **(b)** At depth $`\eta'\le sc`$ below the highest vertex the slice is $`[x_0+c-\eta'/t,\;x_0+c+\eta't]`$. The missing part of a period is contained in the points $`x_0+c+\zeta`$ with $`0\le\zeta\le1`$ and $`\eta'\lt(1-\zeta)t`$.

By (C4), $`t_1+\tau\lt1/12`$. So the part of region (a) with $`y\gt j`$ lies in the lowest cells of row $`j`$. The highest vertex has height $`y_0+s+c`$, and $`s+c-sc=1-(1-s)(1-c)`$. So for $`\delta\ge0`$ region (b) lies in the lowest cells of row $`j+1`$, except for a part below $`y=j+1`$ of height at most $`(1-s)(1-c)\le t^2/2`$.

*Mass outside the horizontal lines, for δ ≥ 0.* Full periods of the area density give $`a_j-\delta\bar b_j+(\delta+s+c-1)\bar b_{j+1}`$. Region (a) loses at most $`t\,M_j(x_0+s)`$. Region (b) loses at most $`t\,(\bar b_{j+1}-M_{j+1}(x_0+c))+Bt^2/2`$. Now use $`s+c-1=t-(1+t)(1-c)\ge t-(1+t)t^2/2`$, $`\lvert M'\rvert\le B`$ and $`M_{j+1}(x_0+c)=M_{j+1}(x_0-(1-c))`$. The area contributes at least

```math
a_j+\delta(\bar b_{j+1}-\bar b_j)+t\,\bigl(M_{j+1}(x_0)-M_j(x_0)\bigr)-B(2t^2+t^3).
```

For the vertical lines let $`\varepsilon\in(0,1]`$ be such that $`x_0+\varepsilon`$ is an integer. Full heights give $`V_j-\delta T_j+(\delta+s+c-1)T_{j+1}`$.

- *Case I:* $`s\le\varepsilon\lt c`$. The line $`x=x_0+\varepsilon`$ loses a height of at most $`(\varepsilon-s)t\le\varepsilon t`$ in region (a) and at most $`(c-\varepsilon)t\le(1-\varepsilon)t`$ in region (b).
- *Case II:* $`\varepsilon\lt s`$ or $`\varepsilon\ge c`$. Then $`x_0`$ is within $`s`$ of an integer. The heights of the regions (a) and (b) are at most $`sc\le t`$, so the losses are at most $`tT_j`$ and $`tT_{j+1}`$.

In both cases region (b) can lose a further $`Tt^2/2`$ below $`y=j+1`$. Put

```math
\rho(x_0)=M_{j+1}(x_0)-M_j(x_0)+\begin{cases}\varepsilon\,(T_{j+1}-T_j)&\text{in Case I,}\\-T_j&\text{in Case II.}\end{cases}
```

Adding up, and using $`Bt^3+Tt^3/2\le t^2`$, we find that the mass of $`Q`$ outside the horizontal lines is at least

```math
a_j+V_j+\delta(\bar b_{j+1}-\bar b_j+T_{j+1}-T_j)+t\,\rho(x_0)-(2B+T+1)\,t^2\qquad(\delta\ge0). \tag{2}
```

*Properties of ρ.*

- The formula for Case I is linear on every cell, with slope at most $`2B+T`$ in absolute value. Its one-sided limits at $`k/12`$ are at least $`R_j(k)`$. (For $`k\ge1`$ they are equal to $`R_j(k)`$. At an integer they are $`M_{j+1}(0)-M_j(0)+T_{j+1}-T_j`$ from the right and $`M_{j+1}(0)-M_j(0)`$ from the left.)
- In Case II, $`\rho(x_0)\ge R_j(0)-2Bt`$.
- Always $`\rho\ge-(B/2+T)`$.

### 4.4 The case δ ≥ 0

The line $`y=j+1`$ meets $`Q`$ at height $`1-\delta`$. If $`1-\delta\le c`$, the slice has length at least 1 and gives at least $`\Lambda_{j+1}`$. If $`1-\delta\gt c`$, the slice is $`[x_0+\alpha-\delta/t,\;x_0+1/c-(1-c-\delta)t]`$, which contains $`[x_0+\alpha,\,x_0+1]`$. In all cases at most the part over $`[x_0,x_0+\alpha]`$ is missing, and $`\alpha\le t/2`$.

- *No multiple of 1/12 inside $`[x_0,x_0+\alpha]`$.* The loss is at most $`\tfrac t2S_{j+1}`$, with the constant value of $`S_{j+1}`$ on that cell. In Case I, $`\rho-S_{j+1}/2`$ is given on this cell by a linear function whose limits at both ends are at least $`\kappa`$ by (C2), so it is at least $`\kappa`$. In Case II the cell is adjacent to an integer, and $`\rho-S_{j+1}/2\ge\kappa-2Bt`$.
- *A multiple $`k/12`$ inside $`[x_0,x_0+\alpha]`$.* The loss is at most $`\tfrac t2\max(S^-,S^+)`$, and $`\rho(x_0)\ge R_j(k)-(2B+T)t`$. By (C2), $`\rho(x_0)-\tfrac12\max(S^-,S^+)\ge\kappa-(2B+T)t`$.

With (1), (2) and (C1) we get $`\nu(Q)\ge1+t\kappa-(4B+2T+1)t^2`$, which is at least 1 by (C4).

### 4.5 The case δ < 0

Here $`j\ge1`$. Put $`d=-\delta\gt0`$ and $`\ell=d/t`$. We ignore the mass below $`y=j`$.

**(i) The highest vertex reaches the line y = j + 1,** that is $`s+c\ge1+d`$. Then $`d\le s+c-1\le s`$ and $`\ell\le s/t=c\lt1`$. Compared with $`\delta=0`$, the part of $`Q`$ in row $`j+1`$ is lower by $`d`$, and region (b) reaches lower into row $`j`$ by $`d`$. So the mass outside the horizontal lines is at least

```math
a_j+V_j+t\,\rho(x_0)-(2B+T+1)t^2-2d(B+T).
```

The line $`y=j`$ meets $`Q`$ in a segment that contains $`[x_0+s,\,x_0+s+\ell]`$. The line $`y=j+1`$ meets $`Q`$ in the segment from $`x_0+\alpha+\ell`$ to $`x_0+c+(s+c-1-d)t`$. So, up to whole periods, the part of $`y=j+1`$ that is missing is contained in $`[x_0-(1-c),\,x_0+\alpha+\ell]`$; if $`\ell\lt1/12`$, it is contained in $`[x_0,x_0+\alpha+\ell]`$, because then the right end point is at least $`x_0+1`$. With (C3), the two lines together give at least $`\Lambda_{j+1}+\sigma\ell+D`$, minus $`(1-c)S\le St^2/2`$ if $`\ell\ge1/12`$, where

```math
D=\int_{I_2}S_{j+1}\,dx-\int_{I_1}S_{j+1}\,dx,\qquad I_1=[x_0,\,x_0+s],\quad I_2=[x_0+\alpha+\ell,\;x_0+s+\ell].
```

*Large ℓ:* $`\ell\ge2t(\tfrac B2+T+S+1)/\sigma`$. By (C4), $`2d(B+T)=2t\ell(B+T)\le\sigma\ell/2`$. Also $`\rho\ge-(\tfrac B2+T)`$ and $`D\ge-tS`$. The remaining $`\sigma\ell/2\ge t(\tfrac B2+T+S+1)`$ gives $`\nu(Q)-1\ge t-(2B+T+1+\tfrac S2)t^2\ge0`$.

*Small ℓ:* $`\ell\lt2t(\tfrac B2+T+S+1)/\sigma`$. By (C4), $`s+\ell+(1-c)\lt\tfrac1{12}`$. So $`[x_0,x_0+s+\ell]`$, which contains $`I_1`$ and $`I_2`$, has at most one multiple of $`1/12`$ in its interior.

- *None.* Then $`S_{j+1}`$ is constant there and $`D=-\alpha S_{j+1}\ge-\tfrac t2S_{j+1}`$. As in 4.4, $`\rho-\tfrac12S_{j+1}\ge\kappa-2Bt`$. Hence $`\nu(Q)-1\ge t\kappa-(4B+T+1)t^2+\ell\,(\sigma-2t(B+T))\ge0`$.
- *One, at $`p=k/12`$.* In Case II this can only be the integer next to $`x_0`$: if $`\varepsilon\ge c`$, then $`x_0`$ lies at most $`1-c`$ to the right of an integer and the interval ends before the next multiple of $`1/12`$. So in both cases $`\rho(x_0)\ge R_j(k)-(2B+T)(t+\ell)`$. Let $`u_1`$ and $`u_2`$ be the lengths of the parts of $`I_1`$ and $`I_2`$ to the left of $`p`$. The interval $`I_2`$ is $`I_1`$ without its first piece of length $`\alpha`$, shifted to the right by $`\ell`$. So $`u_2\le\max(u_1-\alpha,0)`$, and $`w=u_1-u_2`$ satisfies $`0\le w\le s`$. We have

  ```math
  D=w\,(S^+-S^-)-\alpha S^+ .
  ```

  This is linear in $`w`$, so $`D\ge\min\bigl(-\alpha S^+,\;s(S^+-S^-)-\alpha S^+\bigr)\ge t\min\bigl(-\tfrac{S^+}2,\;\tfrac{S^+}2-S^-\bigr)`$, by $`\alpha\le s/2`$ and $`s\le t`$. With (C2), $`\nu(Q)-1\ge t\kappa-(4B+2T+1)t^2+\ell\,(\sigma-(4B+3T)t)\ge0`$ by (C4).

**(ii) The highest vertex does not reach the line y = j + 1,** that is $`s+c\lt1+d`$. Compared with the whole of row $`j`$, the area loses at most $`dB`$ at the top and at most $`tB/2`$ in each of the regions (a) and (b). The vertical lines lose at most $`dT+2tT`$. The line $`y=j`$ meets $`Q`$ at height $`d`$ above the lowest vertex. If $`d\lt sc`$, the missing length is $`1-\tfrac d{sc}\lt1-\tfrac{s+c-1}{sc}=\tfrac{(1-s)(1-c)}{sc}\le t`$. By (C3), $`\Lambda_j\ge\Lambda_{j+1}+\sigma`$. Together, $`\nu(Q)\ge1+\sigma-(t+d)(B+2T+S)\ge1`$ by (C4). ∎

### 4.6 How the lemma is used

The checkers use Lemma 2 for squares with tilt at most $`t_1`$, $`\lvert y_0-j\rvert\le t_1`$ for some $`0\le j\le11`$, and $`x_0\ge12-\tfrac1{12}`$. If $`x_0\lt12`$, then $`Q`$ reaches into the last column of cells of block column 11. The checkers confirm in integer arithmetic that the area density there, and the density of the lines $`y=j`$ there, are at least those of the continued strip pattern. The continued pattern has no vertical line there. So $`\mu(Q)\ge\nu(Q)\ge1`$.

For squares near the left wall ($`y_0\ge12-\tfrac1{12}`$, $`\lvert x_0-i\rvert\le t_1`$), reflect in the diagonal and then in a vertical line. The strip pattern is invariant, and the tilt is again $`\theta`$.

## 5. The remaining positions: exact computation

The program `exact/verify_exact.c` checks all other positions. It works with integers only and contains no floating-point operation.

### 5.1 Branch and bound

A position of $`Q`$ is a point $`p=(x_0,y_0,\theta)`$. The program uses $`u=\tan(\theta/2)`$ instead of $`\theta`$, because $`\cos\theta=(1-u^2)/(1+u^2)`$ and $`\sin\theta=2u/(1+u^2)`$ are then rational. The range $`0\le\theta\le\pi/4`$ becomes $`0\le u\le\sqrt2-1`$. For each start block the domain $`[i,i+1]\times[j,j+1]\times[0,\sqrt2-1]`$ is divided into start boxes of size $`\tfrac1{12}\times\tfrac1{12}\times\tfrac1{64}`$. For each box the program computes a lower bound for $`\mu(Q)-1`$ that holds at every position of the box with $`u\gt0`$. If the bound is positive, the box is accepted. Otherwise it is halved in one of the three directions. The two halves cover the box. So if no box remains open, the accepted boxes cover the domain.

*Upright squares.* For fixed $`(x_0,y_0)`$ let $`u\to0^+`$. Every neighbourhood of the compact set $`Q_0`$ contains $`Q_u`$ for small $`u`$. Hence $`\mu(Q_0)\ge\limsup\mu(Q_u)\ge1`$, and the positions with $`u=0`$ follow from the others.

For $`K\ge26`$, boxes inside the region of Lemma 2 are accepted at once, and so are boxes for which every cell that $`Q`$ can meet has density at least 1 (then $`\mu(Q)\ge1`$ because $`Q`$ has area 1). For $`K=24`$ and $`K=25`$, boxes for which the centre of $`Q`$ lies outside the lower-left quarter are skipped.

### 5.2 Numbers

| Quantity | Unit |
|---|---|
| lengths, $`x_0`$, $`y_0`$ | $`2^{-48}`$ of a cell (a cell is $`\tfrac1{12}`$) |
| $`u`$ | $`2^{-50}`$ |
| angles | $`2^{-52}`$ rad |
| position along an edge, from 0 to 1 | $`2^{-58}`$ |
| mass | 1 tick $`=2^{-44}/144`$; the tables are integers in units of $`2^{12}`$ ticks |

Products are formed with 128 bits. The program is compiled with options that stop it at the first overflow of a signed addition, multiplication or shift, and it checks every conversion from 128 to 64 bits itself. So a completed run also shows that no overflow occurred.

Every rounding goes to the safe side, except in the places listed in 5.6. For these, $`2^{14}=16384`$ ticks (about $`6.5\cdot10^{-12}`$) are subtracted from every bound.

### 5.3 The area part

Let $`g`$ be the area density minus 1 and $`F(p)=\int_Qg`$. Then $`\mu(Q)-1`$ is $`F(p)`$ plus the contributions of the lines. Let $`E_1=A_1A_2`$, $`E_2=A_2A_3`$, $`E_3=A_3A_4`$, $`E_4=A_4A_1`$ be the edges, $`I_i=\int_{E_i}g`$, and let $`K_i`$ be the first moment of $`g`$ along $`E_i`$, measured from its first vertex. For $`\theta\gt0`$ no edge is parallel to the grid, $`F`$ is continuously differentiable, and

```math
\begin{aligned}
\partial F/\partial x_0&=-c\,I_1+s\,I_2+c\,I_3-s\,I_4,\\
\partial F/\partial y_0&=-s\,I_1-c\,I_2+s\,I_3+c\,I_4,\\
\partial F/\partial\theta&=(s^2I_1-K_1)+(sc\,I_2-K_2)+(c^2I_3-K_3)+((1-sc)\,I_4-K_4).
\end{aligned}
```

Let $`h_x`$, $`h_y`$, $`h_\theta`$ be bounds for the distance of a position in the box from its centre. For the angle, $`h_\theta=2h_u/(1+u_-^2)`$, where $`u_-`$ is the smallest $`u`$ in the box. Inside the box every point of an edge moves by at most $`h_x+h_\theta`$ in $`x`$ and $`h_y+h_\theta`$ in $`y`$. The program requires that this is less than one cell. So at every position of the box, $`I_i`$ and $`K_i`$ differ from their values at the centre by at most $`J_i`$: the integral, over those points of the edge that lie within this distance of a side of their cell, of the largest jump of the density to the neighbours across that side (diagonal neighbours included). The factors $`c,s,s^2,sc,c^2,1-sc`$ change by at most $`h_\theta`$. Let $`G_x,G_y,G_\theta`$ be the three derivatives at the centre, and let $`c,s,I_i`$ stand for the values there. Everywhere in the box the derivatives differ from $`G_x,G_y,G_\theta`$ by at most

```math
\begin{aligned}
V_x&=(c+h_\theta)(J_1+J_3)+(s+h_\theta)(J_2+J_4)+h_\theta\textstyle\sum\lvert I_i\rvert,\\
V_y&=(s+h_\theta)(J_1+J_3)+(c+h_\theta)(J_2+J_4)+h_\theta\textstyle\sum\lvert I_i\rvert,\\
V_\theta&=\textstyle\sum J_i+h_\theta\sum\lvert I_i\rvert .
\end{aligned}
```

Integration along the segment from the centre to $`p`$ gives, with $`\Delta=p-\text{centre}`$,

```math
F(p)\ \ge\ F(\text{centre})+\sum_{k\in\{x,y,\theta\}}\bigl(G_k\Delta_k-V_k\lvert\Delta_k\rvert\bigr). \tag{3}
```

The program follows each edge from cell to cell. It computes $`F(\text{centre})`$ as $`\oint G\,dy`$ with $`G(x,y)=\int_0^xg(\xi,y)\,d\xi`$, and the integrals $`I_i`$, $`K_i`$, $`J_i`$.

### 5.4 The lines: bound for small tilts

For the line $`x=J`$ put $`d=J-x_0`$, and let $`e_J^-`$ and $`e_J^+`$ be the heights of the lower and the upper end of its part inside $`Q`$. If the line misses $`Q`$, put $`e_J^\pm=y_0+c`$ for $`d\lt0`$ and $`e_J^\pm=y_0+s`$ for $`d\gt s+c`$. With $`\Phi_J(z)`$, the mass of the line below the height $`z`$, all lines $`x=J`$ together contribute

```math
\sum_J\bigl(\Phi_J(e_J^+)-\Phi_J(e_J^-)\bigr)=\sum_J\bigl(\Phi_{J+1}(e_{J+1}^+)-\Phi_J(e_J^-)\bigr).
```

Let $`w=y_0+c-(J-x_0)\cot\theta`$ be the height at which $`x=J`$ meets the line through $`E_1`$. The line through $`E_3`$ meets $`x=J+1`$ at the height $`w+s-(1-c)\cot\theta=w+u`$, because $`s^2-c(1-c)=1-c`$ and $`(1-c)/s=u`$. With $`t=\tan\theta`$ and $`H=y_0+s+c`$ we get for every $`J`$

```math
\begin{aligned}
e_J^-&=\max\bigl(\min(w,\,y_0+c),\ \min(y_0+(y_0-w)t^2,\,y_0+s)\bigr),\\
e_{J+1}^+&=\min\bigl(\max(w+u,\,y_0+s),\ \max(H-(w+u-H)t^2,\,y_0+c)\bigr).
\end{aligned}
```

So each term of the sum depends on the position only through $`w`$ and the slowly varying quantities $`y_0,s,c,u,t`$. Inserting their extreme values in the box (and keeping only the positive part of the factors of $`t^2`$) gives a lower bound for $`e_{J+1}^+`$ and an upper bound for $`e_J^-`$ that depend on $`w`$ alone. The box determines an interval for $`w`$, which may be unbounded. On it the resulting lower bound for the term is piecewise linear. The program takes its minimum over the ends of the interval (the limits, if it is unbounded) and all break points.

For the lines $`y=J`$ the same formulas hold with $`x_0`$ in place of $`y_0`$, for the right end on $`y=J`$ and the left end on $`y=J+1`$, and with $`w=x_0+s-u+(J-y_0)\cot\theta`$.

The bound for the box is $`F(\text{centre})-\sum_kh_k(\lvert G_k\rvert+V_k)`$ plus these minima.

### 5.5 The lines: first-order bound

The line $`x=J`$ meets $`Q`$ in the segment $`e^-\le y\le e^+`$, where $`e^-`$ is the larger of $`y_0+c-d\cot\theta`$ and $`y_0+(d-s)\tan\theta`$, and $`e^+`$ is the smaller of $`y_0+c+d\tan\theta`$ and $`y_0+s+c-(d-c)\cot\theta`$. For the line $`y=J`$ put $`d=J-y_0`$; the four expressions are in the second table. Since $`\Phi_J`$ is non-decreasing, $`\Phi_J(e^+)-\Phi_J(e^-)`$ is the minimum over the four combinations of the expressions. The program goes through all combinations that can occur in the box. A line that misses $`Q`$ at some positions of the box may be left out, because its contribution is never negative. It may also be kept, because the formula is not positive where the line misses $`Q`$. The program tries both.

Every expression is expanded to first order about the centre of the box. The remainder is at most $`\tfrac12h_\theta^2D_{\theta\theta}+h_\theta h_xD_{x\theta}`$ (with $`h_y`$ in place of $`h_x`$ for horizontal lines). Here $`\theta_-`$ is the smallest tilt in the box, $`h`$ is $`h_x`$ or $`h_y`$, $`D=\lvert d\rvert+h`$, $`D_c=\lvert d-c\rvert+h+h_\theta`$ and $`D_s=\lvert d-s\rvert+h+h_\theta`$. The bounds use $`\tan\theta\le1`$ and $`1/\cos^2\theta\le2`$.

| Line x = J | bound for the second θ-derivative | bound for the mixed derivative |
|---|---|---|
| $`y_0+c-d\cot\theta`$ | $`1+2D/\sin^3\theta_-`$ | $`1/\sin^2\theta_-`$ |
| $`y_0+(d-s)\tan\theta`$ | $`5.25+4D`$ | 2 |
| $`y_0+c+d\tan\theta`$ | $`1+4D`$ | 2 |
| $`y_0+s+c-(d-c)\cot\theta`$ | $`1+1/\sin\theta_-+2D_c/\sin^3\theta_-`$ | $`1/\sin^2\theta_-`$ |

| Line y = J | bound for the second θ-derivative | bound for the mixed derivative |
|---|---|---|
| $`e^-`$: $`x_0+(c-d)\tan\theta`$ | $`3.6+4D_c`$ | 2 |
| $`e^-`$: $`x_0+(d-c)\cot\theta`$ | $`1+1/\sin\theta_-+2D_c/\sin^3\theta_-`$ | $`1/\sin^2\theta_-`$ |
| $`e^+`$: $`x_0+s+d\cot\theta`$ | $`1+2D/\sin^3\theta_-`$ | $`1/\sin^2\theta_-`$ |
| $`e^+`$: $`x_0+s+c-(d-s)\tan\theta`$ | $`2.42+4D_s`$ | 2 |

If the range of an end point leaves the piece of the line on which the density is constant, the largest possible loss from the density beyond it is subtracted. The first-order terms of the area, from (3), and of all lines are added before absolute values are taken. The program uses the larger of the two bounds of 5.4 and 5.5.

### 5.6 Rounding

The following values are rounded without a direction. The table bounds their total effect on a bound. It uses that every table entry is at most $`2^{35}`$ (the program checks this when it reads the file) and that a container has at most 360 cells per side.

| Value | Effect, in ticks |
|---|---|
| $`\cos\theta`$ and $`\sin\theta`$ at the centre: every vertex coordinate is off by at most 4 units, so the area integral changes by at most $`48\cdot4\sqrt2\cdot2^{-48}\cdot2^{35}`$ table units | 140 |
| points where an edge enters the next row of cells: at most 13 per edge, the $`m`$-th off by at most $`m`$ units of $`2^{-58}`$; one unit changes the area integral by at most $`12\cdot360\cdot2^{35}\cdot2^{-58}`$ table units, or 2.11 ticks | 770 |
| midpoints of the pieces of an edge, and shifts in the area integral | 70 |
| derivatives of the area | 10 |
| ends of lines at the centre: at most 8 ends, each off by at most 8 units | 390 |
| coefficients of the first-order terms of the lines | 10 |
| the one break point in 5.4 that is not a multiple of $`2^{-48}`$: at most 6 terms, each off by at most 7 ticks | 42 |
| **Sum** | **1432** |

The program subtracts 16384 ticks. The integrals $`J_i`$ are computed with distances and times that are enlarged by more than these errors. The rounding of $`\cot\theta`$, $`\tan\theta`$ and of the derivatives of the end points is covered by an extra term in the remainder of 5.5. In the bound for small tilts every other value is rounded to the safe side.

## 6. The computations

### 6.1 The exact runs

| Certificate | Bounds computed | Boxes accepted | Time | Result |
|---|---|---|---|---|
| every k ≥ 26 | 1,583,325,986 | 476,353,511 | 861 s, 4 cores | no open box |
| k = 24 | 523,535,910 | 231,761,393 | 464 s, 2 cores | no open box |
| k = 25 | 580,608,902 | 257,992,649 | 424 s, 2 cores | no open box |

The masses, the symmetries, the row equalities (1) and the hypotheses (C1)–(C4) of Lemma 2 are checked in the same program, also with integers. The logs are `exact/verify_exact_k24.log`, `exact/verify_exact_k25.log` and `exact/verify_exact_k26.log`.

### 6.2 A second run that does not use the edge lemma

The checks for $`k=24`$ and $`k=25`$ do not use Lemma 2. For $`26\le k\le100`$ it can be avoided as well. The program `exact/verify_range.c` includes `verify_exact.c`, so the bounds are the same, but it adds $`4076/2^{32}\approx9.5\cdot10^{-7}`$ to the area density of every cell outside the centre class $`(12,12)`$. The positions that had no slack then have measure above 1, and no region is treated separately. The price is a mass that grows with $`K`$:

```math
K^2-\mu(C_K)=8.00400899\ldots-(48K-576)\cdot\frac{4076}{2^{32}},
```

which is greater than 8 for $`26\le K\le100`$. The program derives this range itself, in integers. The run computed 1,677,540,483 bounds, accepted 445,281,228 boxes and left none open (606 s, 4 cores; `exact/verify_range_k100.log`).

So for $`24\le k\le100`$ the theorem does not depend on Lemma 2. A smaller addition gives a longer range, at a cost that grows roughly in proportion to its length. For all $`k`$ at once the lemma is needed.

### 6.3 Tests

- **Bounds against exact values** (`exact/test_exact.py`). For each of the three certificates, 5000 random boxes of all sizes and about 5000 boxes taken from the accepted ones were tested. In each box $`\mu(Q)`$ was computed at five positions, corners included, in rational arithmetic and by a different method (clipping the square to every cell). No bound exceeded an exact value. The bounds stayed at least 16385 ticks below the exact values, that is by the subtracted allowance.
- **The region of Lemma 2.** For 5000 random squares in this region the exact value of $`\mu(Q)`$ was at least 1. An earlier test with 1.2 million squares in quadruple precision (`k26_and_up/check_lemma.c`) found that the smallest value of $`(\nu(Q)-1)/\tan\theta`$ was $`3.00\cdot10^{-3}`$; the proof guarantees at least $`\kappa-(4B+2T+1)\tau\gt1.64\cdot10^{-3}`$.
- **Use of the symmetries** (`k26_and_up/check_sample.c`). The full measure was built for K = 26, 27 and 40 and evaluated on 10⁶ random squares each, with no restriction on position or direction. No value was below 1 apart from rounding (at most 3·10⁻¹², in the centre, where the value is exactly 1).

### 6.4 Runs in double precision

Before the exact program existed, each certificate was accepted by two separately written programs in IEEE double precision with estimated tolerances. They are kept in `k24_k25/` and `k26_and_up/` as an additional check. The table shows the runs of the corrected programs.

| Certificate | Programs | Boxes | Result |
|---|---|---|---|
| every k ≥ 26 | `verify_cover.c`, `verify2.c` | 1.72·10⁹, 2.30·10⁹ | no open box |
| k = 24 | `verify_finite.c`, `verify_finite_b.c` | 5.14·10⁸, 5.15·10⁸ | no open box |
| k = 25 | `verify_finite.c`, `verify_finite_b.c` | 5.70·10⁸, 5.70·10⁸ | no open box |

**A corrected error.** The first version of all four programs had an error in the bound for the lines. The cumulative mass of a line is constant outside the container, so its slope there is 0. The programs used the density of the first or last cell of the line instead. If the approximate end of a chord lies outside the container, the computed bound can then be larger than the true one. The owner of this repository found the error on 23 December 2026. An independent checker of the owner, written in Rust, covered the first column of start blocks of k = 24 and the blocks with the smallest margins of the other two certificates; there the error never took effect.

- The four programs now use the slope 0 outside the container, and all six runs were repeated from the start.
- `k24_k25/test_slope.c` compares the rule of a program with exact values for random chords. If the upper end lay below 0, the old rule was too large in 209,581 of 491,029 cases; if the lower end lay above the side of the container, in 104,160 of 491,100 cases. The new rule was never too large.
- No effect on the old runs was found. In the blocks along the wall for k = 24 the wrong rule was used 45,020 times, always with a density of 0. This agrees with the report of the owner.
- The exact program (section 5) and the Lean proof (section 7) never contained this error.

The checkers rejected three earlier versions of the certificates, each time because of a small region that random sampling had missed. The certificates were then repaired and checked again from the start.

## 7. Formal proof in Lean 4

### 7.1 The theorem

The directory `lean/` contains a proof of the whole theorem in Lean 4.37.1 with Mathlib v4.37.1 (about 6,400 lines). The main statement is

```lean
theorem main (k : ℕ) (hk : 24 ≤ k) : IsLeast {L : ℝ | Packs (k ^ 2 - 8) L} k
```

`Packs n L` says that $`n`$ unit squares with disjoint interiors, each with its own centre and angle, lie in $`[0,L]^2`$. A second theorem (`main_range`) gives the same for every $`n`$ with $`k^2-8\le n\le k^2`$.

### 7.2 What is trusted

There is no `sorry` and no axiom of our own. The proof has two layers.

- *The mathematics.* `isLeast_of_tests` (one side $`K`$) and `isLeast_large` (all $`K\ge26`$) say: if finitely many tests of a table return `true`, then the smallest side is $`K`$. Lean's kernel checks these theorems. They depend on Lean's three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). They contain Lemma 1, the symmetries, the bounds, the branch and bound search, the region without slack, the passage to every $`K`$ and the total masses. A second type checker, nanoda (written in Rust), accepted both theorems together with everything that they use from Mathlib (39,035 declarations).
- *The computations.* That the tests return `true` is established by `native_decide`: Lean compiles the test, runs it and accepts the result as an axiom. There are 54 such axioms, listed in `lean/axioms.txt`. For them the Lean compiler, the C compiler that comes with Lean, the GMP library and the computer are trusted in addition to the kernel. Lean's kernel alone has not checked the computations.

The certificates are not trusted and do not occur in the theorem.

All 54 tests returned `true`. The searches took about 7.1 hours in total on one core of an Intel Xeon at 2.1 GHz:

| Case | Searches | Other tests | Time of the searches, one core |
|---|---|---|---|
| k = 24 | 13 | 4 | 8,357 s |
| k = 25 | 13 | 4 | 7,876 s |
| every k ≥ 26 | 14 | 6 | 9,409 s |

### 7.3 How the Lean proof differs from sections 4 to 6

- **Coordinates.** A square is given by its slope $`\tau=\tan\theta`$ and by the places where its edges meet the integer lines near it, instead of $`(x_0,y_0,\theta)`$. For each direction of lines there are two cases: one line crosses the square between two opposite edges, or two neighbouring lines cut off two opposite corners.
- **Area.** The square is compared with a fixed reference square. The difference of the two masses is bounded below by one integral along each of the four edges (`Pinwheel.lean`, `AreaLower.lean`), instead of the derivatives of 5.3.
- **Lines.** In these coordinates the ends of the chords are simple functions of the position, and one bound serves for all slopes, instead of the two bounds of 5.4 and 5.5.
- **The region without slack for $`K\ge26`$.** `strip_place` takes the place of Lemma 2. It covers slopes up to $`15252/2^{24}\approx1/1100`$ and squares whose lowest corner is within $`1/24`$ of a line $`y=j`$, a much larger region than that of Lemma 2.
- **All $`K\ge26`$.** The search runs in the container of side 27. A translation by whole units carries the result over to every $`K\ge26`$.

### 7.4 The earlier partial formalization in Coq

The directory `coq/` (Coq 8.18, MathComp-Analysis 1.0.0) contains Lemma 1 for an arbitrary measure on the plane, the total masses for $`k=24`$ and $`k=25`$, and the passage from the container of side 27 to every $`k\ge26`$ with the conditions on the sums. There the covering condition is a hypothesis: `reduction_24`, `reduction_25` and `reduction_26up` say that if every closed unit square in the open container of side 24, 25 or 27 has measure at least 1, then $`s(568)=24`$, $`s(617)=25`$ or $`s(k^2-8)=k`$ for every $`k\ge26`$. Coq's kernel checks everything in these files, including the sums over the tables.

## 8. What is not covered

- No peer review. No human has checked the proofs or the programs line by line.
- The Lean proof trusts compiled code for the finite computations (7.2). A proof that Lean's kernel checks completely would have to run the same searches inside the kernel. This has not been tried.
- The Lean proof and the C program have the same author (Claude) and use the same certificates. An error in the certificates would not matter, because both check them completely.
- The cases $`k\le23`$ and the family $`k^2-9`$ are not treated.

## 9. Relation to earlier results

- For $`k^2-7`$ the Squares Project lists the equality $`s(k^2-7)=k`$ for every $`k\ge11`$, by Karakuş ([T-437](https://squaremath.org/result/t-437.html)), de Winter ([T-439](https://squaremath.org/result/t-439.html), [T-442](https://squaremath.org/result/t-442.html)) and Vachharajani ([T-443](https://squaremath.org/result/t-443.html)). For $`k\ge22`$ there is a complete proof in Lean (Vachharajani, [release v1.5.0](https://github.com/pj-mathematician/square-packing-proofs/tree/main/k2minus7-family-lean)).
- T-443 uses one measure with pixel rates and rail rates, of period 1 away from the walls, for all $`k\ge22`$ at once. The measures here are of the same kind: area densities on cells, densities on lines and, for $`k\ge26`$, period 1 away from the walls. They were computed from scratch, by linear and quadratic programming; no file of T-443 or T-458 was used.
- For $`k^2-8`$ the project lists the strict bound $`s(k^2-8)\gt k-0.95/k`$ for $`k\ge10`$ by de Winter ([T-458](https://squaremath.org/result/t-458.html)). [T-462](https://squaremath.org/result/t-462.html) (cyanseek) improves the bound for $`k\ge32`$, again as a strict inequality below $`k`$. The report behind T-458 ([issue #1352](https://github.com/jlevy/squares/issues/1352), 20 December 2026) calls it open whether the side can be shorter than $`k`$ at all. For $`k\ge24`$ the theorem answers this: it cannot. A search of the project's issues and pull requests on 23 December 2026, repeated on 24 December, found no claim of the equality apart from the results for very large $`k`$ described next.
- For very large $`k`$ the equality was known or reported before. Karakuş proved in Lean that the largest $`c`$ with $`s(k^2-c)=k`$ is at least a constant times $`k^{3/8}`$ for all sufficiently large $`k`$, without an explicit threshold. Ryu reported ([issue #414](https://github.com/jlevy/squares/issues/414), a preprint without human peer review) that more than $`10^{-4}\sqrt k`$ squares must be removed before the side can shrink when $`10^8\le k\le2.5\cdot10^{15}`$, with further bounds beyond that range. This would give $`s(k^2-8)=k`$ for every $`k\ge6.4\cdot10^9`$. The range $`24\le k\lt6.4\cdot10^9`$ is new to our knowledge, and the proof here does not use these results.
