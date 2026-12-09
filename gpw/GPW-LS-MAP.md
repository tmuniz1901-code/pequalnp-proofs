# GPW-LS-MAP: Goos-Pitassi-Watson index-gadget lifting (rev 2017, Sec 3) vs our record

Parameters: m = N^20 (paper m=poly(n)); thick = MinDeg_i >= m^(17/20) all i; avg-degree threshold m^(19/20);
potential delta(A) = -log(|A|/m^n); budget delta(B) <= m^(2/20); k comm bits, k + 40k/log m + N <= m^(2/20) rounds;
U random of size m^(7/20); V = {w : w_j = b on U}; fibre-miss prob <= 2^(-m^(3/20)); Claim 9 bound 3/4; B-loss factor 2.

| paper step | statement in a few words | record id (state) | glue left |
|---|---|---|---|
| Sec 3.1-3.2 defs | Graph_i(A), AvgDeg, MinDeg, thick, delta, projections, pruning | none | Lean defs for fibres/delta (MISSING) |
| Lemma 6 / Alg 2 (3.5) | AvgDeg_i>=d all i => A'<=A, MinDeg>=d/2n, delta(A')<=delta(A)+1 | a5d2511de30b GPW-THICK (accepted) = absolute-loss form: lose <= J d m^(J-1), MinDeg>=d | relative form: need loss <= |A|/2 from AvgDeg hypothesis (n|A|/d rounds); a5d2 loss bound is absolute, so a bridge using |A|>=d*|A_[n]-i| is MISSING |
| Prop (0) | random U of size m^(7/20) meets every fibre, prob > 1-2^(-m^(3/20)) | c4e20e3b35c6 GPW-HITNUM (accepted) = numbers 4 m^N (m-N^17)^(N^7) <= m^(N^7) (miss prob <= 1/4, N-coordinate count) | probabilistic-to-counting statement and N^7 subset choice; paper's bound is 2^(-m^(3/20)) not 1/4 (not needed if 1/4 used, but then (3) needs 1/8 slack): MISSING bridge |
| Prop (1) | MinDeg_j(A_[n-1]) >= MinDeg_j(A) (thick preserved) | none | easy, MISSING |
| Prop (2) | delta(A_[n-1]) = delta(A) - log m + log AvgDeg | none | arithmetic on cardinalities, MISSING |
| Claim 10 | W subset {0,1}^m: |Bad(W)| <= 6 delta(W) (entropy, H(1/4)<0.82) | none | MISSING (entropy; or combinatorial replacement) |
| Claim 9 | delta(W)<=m^(11/20) => Pr_U[V cap W = empty] <= 3/4 | none (only HITNUM numbers, a different union bound) | MISSING (iterated sampling, 1-x<=e^(-2x), sum of 14(delta+2i)/m) |
| Prop (3) | E_U |B_V|/2^(m(n-1)) >= 5/8-type bound; Markov => prob >= 1/8 > 2^(-m^(3/20)); delta(B')<=delta(B)+1 | 833e1d26be36 GPW-LOSS (accepted) = 2^(m+1) loss form, counting version | bridge from counting form to Markov step and union with Prop (0): MISSING |
| Lemma 7 (Projection) | thick A, delta(B)<=m^(2/20): for every i,b a b-mono rectangle U x V with (1)-(3) | 0407507b83d4 GPW-PROJECT (accepted question): N^7 pointer choices keep projections, fixed bit, Bob factor <= 2 | restate as Lemma 7 (thick, delta(A') form via Prop (2)): glue MISSING; parent a09916630b98 GPW-PIECES parked, open |
| Alg 1 (3.3) | simulation: comm iteration (lines 3-14) vs query iteration (15-21) | a09916630b98 piece (2), open | MISSING: define algorithm as decision tree over protocol tree |
| Claim 8 | invariants (i) A_I thick, (ii) AxB in R_v, (iii) g(x_i,y_i)=z_i for queried i | none | MISSING (uses Lemma 6 with d=m^(19/20)/2, d/2n >= m^(17/20); Lemma 7) |
| Potential accounting (3.4) | delta(A) +2 per comm, -(log m)/20 per query, <= 40k/log m queries, delta(B)<=m^(2/20) | none | MISSING arithmetic |
| Final step (extended run) | one coordinate left: |A|>=m^(17/20), |B|>=2^(m-m^(2/20)), not monochromatic => exists (x,y) in R_v with g^N=z | none | MISSING (rectangle: mono rows A has <= 2^(m-|A|) columns) |
| Thm 3 | Pcc(f o g^N)=Pdt(f)*Theta(log n); needs N^k... m=N^20 | a09916630b98 FEEDS LIFT-NUMBERS (finding 94e6244c6e0f) | assemble from the above: MISSING |

## Missing pieces, stated precisely (each a proposal)
1. THICK-REL: AvgDeg_i(A)>=d all i, n>=2 => exists A'<=A, MinDeg_i(A')>=d/(2n) all i, |A'|>=|A|/2.
2. PROJ-P1P2: with A_[n-1]= projection of A off coordinate n: MinDeg_j(A_[n-1])>=MinDeg_j(A); delta(A_[n-1])=delta(A)-log m+log AvgDeg_n(A).
3. BAD-ENT (Claim 10): W subset {0,1}^m, Bad(W)={j : #{w in W : w_j=b} < |W|/4} has |Bad(W)| <= 6*delta(W), delta(W)=m-log|W|.
4. CLAIM9: delta(W)<=m^(11/20) => Pr over random U (|U|=m^(7/20)) of V_U cap W = empty is <= 3/4 (V_U = {w: w|U = b}), assuming BAD-ENT; m large.
5. PROJ-B: average over U of |B_V| density >= 5/8 |B|/2^(mn) => with prob >=1/8 delta(B_V)<=delta(B)+1; glue with GPW-LOSS and GPW-HITNUM to Lemma 7.
6. ALG1: the simulation as a decision tree with Claim 8 invariants and potential (-(log m)/20 per query), given Lemma 6 and 7 as hypotheses.
7. FINAL: single-coordinate stage: |A|>=m^(17/20), delta(B)<=m^(2/20) => A x B not g-monochromatic (index gadget).
