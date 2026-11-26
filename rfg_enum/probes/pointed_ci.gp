\\ Independent PARI/GP cross-check of the four pointed/loop cycle-index
\\ proposals in ../core.py (OEIS_PROPOSALS), built on Andrew Howroyd's
\\ digraph library: download the "PARI Program" link of OEIS A350794
\\ (a350794_1.txt) into this directory, then run
\\     gp -q pointed_ci.gp
\\ (verified with standalone gp 2.17.4, 2026-07-21; each printed row is
\\ digit-exact against the corresponding b-file to n = 8, and the loopless
\\ PointedInitially row reproduces A351052, independently confirming the
\\ loop-encoding bijection stated in count_nonisomorphic_cfgs).
\r a350794_1.txt

\\ Entry-pointed initially connected digraphs: D X (Point(S)*exp(-S)),
\\ the pointed analogue of the library's Initially() (A051421).
PointedInitially(graphs, yf=e->2)={my(E=InvGgfCIData(graphs, yf)); UnlabeledOgf(MulGgfCIData(graphs, MulCIData(PointCIData(-LogCIData(E)), E), yf))}

\\ Marks an ordered pair of distinct fixed vertices (both on 1-cycles).
Point2CIData(S)={vector(#S, i, my(v=S[i], xi=0); forpart(p=i-1, xi++; my(k=#select(t->t==1, Vec(p))); v[xi]*=k*(k-1)); v)}

\\ Entry+exit-pointed digraphs: Robinson Eqn 20 with each endpoint S factor
\\ pointed; a1 = the n=1 entry=exit term, added separately.
PointedInitFinally(graphs, a1, yf=e->2)={my(E=InvGgfCIData(graphs, yf), S=-LogCIData(E), Pt=PointCIData(S), PtE=MulCIData(Pt, E), big=MulGgfCIData(graphs, MulGgfCIData(PtE, PtE, yf), yf)); a1*x + UnlabeledOgf(Point2CIData(S)) - UnlabeledOgf(Pt)^2 + EulerMTS(UnlabeledOgf(S))*UnlabeledOgf(big)}

N = 8;
print("unlabeled_cfgs_loops:                 ", Vec(PointedInitially(GraphCIData(N, DigraphWithLoopEdges))));
print("A351052 cross-check (loopless):       ", Vec(PointedInitially(GraphCIData(N, DigraphEdges))));
print("unlabeled_cfgs_single_sink:           ", Vec(PointedInitFinally(GraphCIData(N, DigraphEdges), 1)));
print("unlabeled_cfgs_single_sink_loops:     ", Vec(PointedInitFinally(GraphCIData(N, DigraphWithLoopEdges), 2)));
print("unlabeled_single_source_sink_loops:   ", Vec(InitFinallyV(GraphCIData(N, DigraphWithLoopEdges))));
quit
