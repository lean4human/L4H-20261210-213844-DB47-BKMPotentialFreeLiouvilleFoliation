# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Liouville foliation of the potential-free Benenti system

## Original statement

    Describe the Liouville foliation of this system. For every pair $(h,f)\in\mathbb R^2$, classify the topology and connected components of the full joint level $\Phi^{-1}(h,f)$, including its singular part. Describe its intersections with $R$ and $C$, and how they meet the repeated-root boundary $B$ in the full joint level.
    
    Determine which integral values are bifurcation values for this family. Use failure of local topological triviality over the integral values as the criterion. Determine it both for the full fibers and for the fibers with the regions and boundary distinguished. A region-preserving trivialization over a neighborhood $U$ of $(h,f)$ is a homeomorphism $\Phi^{-1}(U)\cong U\times\Phi^{-1}(h,f)$ over $U$ that carries the preimages in $R$, $C$ and $B$ to the products with the corresponding portions of the central fiber.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev, Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry, arXiv:2611.39065v1 (2026). Section 4.1, Problem 5, PDF page 27.

## Definitions and assumptions

    Use the real phase space $T^*\mathbb R^2$ with canonical coordinates $(w,z,p_1,p_2)$ and its canonical symplectic form. For the Benenti system without potentials, the paper uses
    $$
    M=\begin{pmatrix}-w&1\\-z&0\end{pmatrix},
    \qquad
    g^{-1}=\begin{pmatrix}0&1\\1&w\end{pmatrix}.
    $$
    Its geodesic Hamiltonian and commuting first integral are
    $$
    h_0=\tfrac12(2p_1p_2+wp_2^2),
    \qquad
    f_0=\tfrac12(-p_1^2-2wp_1p_2+(z-w^2)p_2^2).
    $$
    Let $\Phi=(h_0,f_0)$ and $\Delta=w^2-4z$. The two lifted regions in phase space are $R=\{\Delta\ge 0\}$ and $C=\{\Delta<0\}$. The eigenvalues of $M$ are $\lambda_{1,2}=(-w\pm\sqrt{\Delta})/2$, with the square root understood over the complex numbers when $\Delta<0$. Both regions refer to this real phase space. The repeated-root boundary is $B=\{\Delta=0\}\subset R$.
