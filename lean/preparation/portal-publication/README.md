# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Witt-type dependence of rank recurrences for twisted triangular Cholesky zero fibers

## Original statement

    Determine the rank distribution of the twisted zero fiber
    $$\{U\in T_n(\mathbb F_q)\mid U^TGU=0\}$$
    by a recurrence, and determine how the recurrence depends on the Witt type of $G$ and its position relative to the standard coordinate flag.
    
    For $0\le k\le n$ and $r\ge 0$, let $Z_{k,r}(G)$ consist of the matrices in this fiber of rank $r$ whose columns after column $k$ are zero. Put $a_{k,r}=|Z_{k,r}(G)|$. The desired distribution is $a_{n,r}$. For $k<n$ and $U\in Z_{k,r}(G)$, write $W=\operatorname{im}U$, $L=F_{k+1}\cap W^{\perp_G}$, and $E_k(U)=|\{x\in L:B(x,x)=0\}|$.
    
    Establish the initial values $a_{k,0}=1$ and $a_{0,r}=0$ for $r>0$ and the recurrence
    $$a_{k+1,r+1}=q^{r+1}a_{k,r+1}+\sum_{U\in Z_{k,r}(G)}\bigl(E_k(U)-q^r\bigr).$$
    
    Determine the extension coefficient using the restriction of $B$ to $L$. Write $t=\dim L$ and $d=\dim(L/\operatorname{rad}(B|_L))$, where the radical consists of the vectors in $L$ orthogonal to all of $L$. In odd characteristic and positive even $d$, call the induced nondegenerate form split if it has a totally isotropic subspace of dimension $d/2$. Verify the coefficient formula
    $$E_k(U)=\begin{cases}
    q^t & \text{characteristic two and the restriction is alternating},\\
    q^{t-1} & \text{characteristic two and the restriction is nonalternating},\\
    q^t & \text{odd characteristic and } d=0,\\
    q^{t-1} & \text{odd characteristic and } d \text{ is odd},\\
    q^{t-1}+(q-1)q^{t-d/2-1} & \text{odd characteristic and positive even }d,\ \text{split},\\
    q^{t-1}-(q-1)q^{t-d/2-1} & \text{odd characteristic and positive even }d,\ \text{nonsplit}.
    \end{cases}$$
    Here alternating means $B(x,x)=0$ for every $x$ in the indicated space.
    
    For the last column, establish $t=n-r$ and $d=n-2r$ in this formula. In odd characteristic with $d>0$ even, the plus sign corresponds to the ambient form being split. In characteristic two, the alternating case at this step corresponds to $W$ containing the unique vector $c_G$ satisfying $B(c_G,x)^2=B(x,x)$ for every $x\in\mathbb F_q^n$. Exhibit two congruent nondegenerate symmetric forms over $\mathbb F_3$ in dimension two with different rank-one counts for the same standard coordinate flag.

## Source or original work

    Hongfeng Wu and Kai Zhou, Singular Cholesky Fibers over Finite Fields, 2026, Section Eight, item Five, page Forty-Three.

## Definitions and assumptions

    Let $\mathbb F_q$ be any finite field, let $n\ge 0$, and let $G$ be a symmetric $n\times n$ matrix over $\mathbb F_q$ with $\det G\ne 0$. The set $T_n(\mathbb F_q)$ consists of all upper triangular $n\times n$ matrices in the standard ordered coordinates. Write $B(x,y)=x^TGy$ and $F_k=\operatorname{span}(e_1,\ldots,e_k)$ for $0\le k\le n$.
