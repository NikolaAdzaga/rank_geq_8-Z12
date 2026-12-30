default(parisizemax, 4*10^9);
T0 = getabstime(); FAILS = 0; NCHK = 0; CUR = 1;
\\ chk records one item of the current check; done prints the line of check V<k>
chk(name, b) = if(!b, CUR = 0; print("   failed item: ", name));
done(k, descr) = { NCHK++; if(!CUR, FAILS++); print("V", k, " ", descr, ": ", if(CUR, "OK", "FAILED")); CUR = 1 };

\\ formulas of the paper, valid for a rational number or an indeterminate T
DD(t) = 4*(t^2+t+1)^3/(t^2*(t+1)^2);
fz(z, x) = (x-1)^2 - 4*z*x^3;
orb(t) = [t, 1/t, -1-t, -1/(1+t), -(1+t)/t, -t/(1+t)];
BAD = Set([0, 1, -1, -2, -1/2]);
H0(T) = T^2+T+1;
U0(T) = T*(T-1)*(T+1)*(T+2)*(2*T+1);
P6(T) = T^6+3*T^5-5*T^3+3*T+1;
N5(T) = T^6+2*T^5-T^4-2*T^3+4*T^2+4*T+1;
N4(T) = T^6+4*T^5+4*T^4-2*T^3-T^2+2*T+1;
gam(T, x) = (N4(T)*x - H0(T)^3)/(P6(T)*x - N5(T));
gami(T, x) = (N5(T)*x - H0(T)^3)/(P6(T)*x - N4(T));
Q1(T, s) = -U0(T)*(P6(T)*(s^2+s+1) - N5(T)*s^2);
Q2(T, s) = U0(T)*(P6(T)*(s^2+s+1) - N4(T)*(s+1)^2);
K0(T) = (T-1)*(T+2)*(2*T+1);
S0(T) = -(T^3+3*T^2-1)/(3*T*(T+1));
SA(T) = -(T^3+2*T^2-T-1)/(T*(T+1));
Y0(T) = K0(T)*(T^3-3*T-1)/3;
AL0(T) = K0(T)*(T^3+3*T^2-1)/3;
CA(T) = -U0(T)*T*(T+1)*(T^3-3*T-1);
CB(T) = -U0(T)*P6(T);
SM(T, m) = (S0(T)*m^2 - 2*Y0(T)*m + CB(T) + CA(T)*S0(T))/(m^2 - CA(T));
S1(T) = -(T^9+9*T^8+45*T^7+87*T^6+27*T^5-72*T^4-60*T^3-9*T^2-1)/(9*T*(T+1)*P6(T));
{PF(T) = [T^6-3*T^5+6*T^4+13*T^3-6*T^2-15*T-5, T^6+9*T^5+36*T^4+61*T^3+36*T^2+9*T+1,
  5*T^6+15*T^5+6*T^4-13*T^3-6*T^2+3*T-1, T^8+T^7+19*T^6+106*T^5+178*T^4+106*T^3+19*T^2+T+1,
  T^8+7*T^7+40*T^6+43*T^5-32*T^4-53*T^3+T^2+16*T+4, 4*T^8+16*T^7+T^6-53*T^5-32*T^4+43*T^3+40*T^2+7*T+1]};
D1(T) = vecprod(PF(T));
\\ Tate normal form with a point of order 12, and the parameter of the 2-isogenous curve
{E12(tau) = my(c=(3*tau^2-3*tau+1)*(tau-2*tau^2)/(tau-1)^3, b=c*(2*tau-2*tau^2-1)/(tau-1));
  ellinit([1-c, -b, -b, 0, 0])};
T12(tau) = (2*tau-1)^2/(2*tau*(1-tau));

\\ true if the polynomial F has no rational zero outside BAD
noadm(F) = poldegree(F) < 1 || #setminus(Set(nfroots(, F)), BAD) == 0;
\\ squarefree part of the rational r, given the primes pr that may divide it to an odd power; 0 if another prime does
{sqpart(r, pr) = my(N=numerator(r)*denominator(r), d=sign(N));
  foreach(pr, p, my(v=valuation(N, p)); N /= p^v; if(v%2, d *= p));
  if(issquare(abs(N)), d, 0)};
\\ the x-coordinates of P1, P2, P3, P4 of (eq:pair), (eq:P3P4) for the parameter s
fourx(t0, s) = my(h=s^2+s+1); [h/s^2, h, gam(t0, h/s^2), gami(t0, h/(s+1)^2)];
\\ integral model Y^2 = X^3 + d L^2 (X + 4 z d L^2)^2 of d y^2 = f_z(x), L = den(z), d an integer
twmodel(z, d) = my(L=denominator(z)); [0, d*L^2, 0, 8*z*d^2*L^4, 16*z^2*d^3*L^6];
\\ its points with the given x-coordinates, X = -4 z d L^2 x, Y = 4 z d^2 L^3 y; 0 if some f(x)/d is not a square
{twpts(z, d, xs) = my(L=denominator(z), y, v=List());
  foreach(xs, x, if(!issquare(fz(z, x)/d, &y), return(0)); listput(v, [-4*z*d*L^2*x, 4*z*d^2*L^3*y]));
  Vec(v)};
\\ quadratic twist of E by d
etwist(E, d) = ellinit([0, d*E.b2, 0, 8*d^2*E.b4, 16*d^3*E.b6]);
\\ gcd of #E(F_p) over the good primes 5 <= p <= B, a multiple of the order of the torsion subgroup
{tgcd(a, B) = my(E=ellinit(a), g=0);
  forprime(p=5, B, if(E.disc%p, g=gcd(g, ellcard(ellinit(a, p))))); g};
\\ the same over the primes with d a non-zero square mod p: a multiple of #E(Q(sqrt d))_tors
{gcdK(a, d, B) = my(E=ellinit(a), g=0);
  forprime(p=5, B, if(E.disc%p && kronecker(d, p)==1, g=gcd(g, ellcard(ellinit(a, p))))); g};
\\ Independence certificate. If l || N_p = #E(F_p), then R -> (N_p/l) R mod p maps E(Q) to a group of order l
\\ and kills torsion of order prime to l. If the matrix of these maps has rank #pts over F_l, the points are
\\ independent. pv = the primes to use ([] = search p < 3000). Returns [rank, primes, N_p]; rank 0 on bad input.
{cert(a, pts, l, pv) = my(E=ellinit(a), n=#pts, den=1, M=List(), used=List(), Ns=List(), rk=0, expl=#pv>0);
  foreach(pts, P, if(!ellisoncurve(E, P), return([0, [], []])); den=lcm(den, denominator(P)));
  foreach(if(expl, pv, primes([5, 3000])), p, my(Ep, N, g=0, row, r2);
    if(rk==n && !expl, break);
    if(E.disc%p==0 || den%p==0, if(expl, return([0, [], []]), next));
    Ep=ellinit(a, p); N=ellcard(Ep);
    if(valuation(N, l)!=1, if(expl, return([0, [], []]), next));
    foreach(ellgenerators(Ep), R, my(R2=ellmul(Ep, R, N/l)); if(R2!=[0], g=R2; break));
    row=vector(n, i, my(R=ellmul(Ep, Mod(pts[i], p), N/l)); if(R==[0], 0, elllog(Ep, R, g, l)));
    r2=matrank(Mod(matconcat(Col(concat(Vec(M), [row]))), l));
    if(expl || r2>rk, listput(M, row); listput(used, p); listput(Ns, N); rk=r2));
  [rk, Vec(used), Vec(Ns)]};
\\ Weierstrass model of v^2 = u^4+a u^3+b u^2+c u+e; the point at infinity with v ~ u^2 is the origin
wmodel(a, b, c, e) = my(be=b-a^2/4); [a, be, 2*c, -4*e, -4*be*e];
wpoint(a, b, u, v) = my(X=2*(v+u^2+a*u/2)); [X, 2*(X+b-a^2/4)*u];
wback(a, b, P) = P[2]/(2*(P[1]+b-a^2/4));

\\ Fisher's curve: the points R_1, ..., R_4 of the proof of Theorem (thm:record), on its minimal model
{QF = [
 [34041292371237064006426894957396/630763225, 66204769563702181648309208636101377723512158736/15841618395875],
 [-3925299848487219649803111424581267172504307567199407913441245040118981868/137194342227669518519498512006351993035192663119881, 22842024253754429037657080561785875269591709783412591343934007046468346667249098446804083045186137431599118192/1606957173720562553134392492036223587414467589358506324505368702826998453221],
 [34396396322282805835691520585756626787219271296794743776416028880395727371083219104/484900109842890380829228824741997715427442294522315097791225, 4026147990177777010257053688570100097820122036459101202734213304650511740019205983949300520214472637860883761166365597379528/337659072927765759013309287184879322340988288683024746195867377940161451743713659393482125],
 [-1360157677325654026821400382914648821099795934113255313220731687021750378269683124822984403863493256698970/95210567235402459537983154136285200689965053149892391652528137442637637800647451769, 370685526171259919765184269719379305784467970007299015848801757929842196923020385238912398229715366382305152064525129755759650894029117089726075578691605210700/29378372210259503406799373066960078670967941610317399339241376984463056059070657785847424233217595325991594921693465686427853]];}
\\ the prime factors of -d0 as printed in (eq:d0)
PD0 = [5,47,331,367,56543,541669,71755183,7084692437,10416782549,108031483493,152831335669,335633108011,2717180669141,3623231878789,1002445216271287,11882118991102741,1299191550229849691,4837808951939281343,20543761575297259743443,904488635167697713130911,4868862492876337836806657192017];
\\ Table (tab:ties): [t0, digits of d, sign of d, root number of the twist, six points on the minimal model of E_t0, prime factors of |d|]
{TIES = [
 [136250/29601, 219, 1, 1,
  [[36942058536678896625, 41448919589550865715463314662],
   [32759641624440479850, 86158367801450315742417467062],
   [7799455463851058031, 312803876557218100682449398064],
   [67536753983723643825, 325583659454350025193050287462],
   [88968136411056293415, 628290086040065957453320659772],
   [660750980183544551325, 16890918612236252777190840817462]],
  [2,5,47,157,1204783,2221757,2475497,2839471,38363447,59636761,124838699,325443511,2417308681,7196227739,299966634883,1488419928101,473211979288291,3267229310998421,482655776226443245018591,20243396470558096860444271567,7297964909872834536042512125487]],
 [474331/100096, 235, 1, -1,
  [[3381582657678094595391, 317798837174699492653979100463456],
   [1405307609816280252915, 524765710721840000489508602178592],
   [5182458350371657727295, 99515663037413274888605365739872],
   [5809169908678191267135, 8373221198553485598701485793632],
   [6300275580642266589471, 43095447699485136548183136831232],
   [25698851534528457561883767/4489, 7540653954712106685208830187241252320/300763]],
  [3,41,137,1217,116507,494381,2179188761,421245482861059,20487170221491287,6813709267890270399862426926457,4862047689345993438910913808956851,5688304023320902568806551144245773,6518179685635340395175967606202817,163262047060142028630898870008828185282340019]],
 [4888448/758765, 277, 1, 1,
  [[20970067814964567466010967, 496591927893119661744866949211476716116],
   [62860942214552355866740567, 5239961022805830002556384174024786516],
   [57975572744384610409241967, 56097282454580990820241436028971360116],
   [177047020645511504721795927, 1994299577244738077567579471279411794516],
   [52258598034561837208087617, 131488510966568126706718335430338736966],
   [42271752946059488735003414583/289, 6796720613937993899562259363016269627899668/4913]],
  [3,5,2351,2383,2657,6581,12479,21379,56857,46927171,102136939,1904385961,2500934273,55096867603637,284450078860609,681842079052868807,7814686703516538301063,13557450610412952636979,119512541199528581161003,77714498312190707120429830763147,2020984507539639859175554948684859,341964634767480383333228469249821911]],
 [65281/54720, 209, -1, 1,
  [[-2989863404519469920, 6995768683639734630607549360],
   [10655036526409965352, 27770115828849915693054478576],
   [-1612366285436148320, 4423900631065189129485603760],
   [540264925906143942595/4, 12544631527256833935404497716455/8],
   [20269619893966105186720/169, 2882001444306457588145290707326320/2197],
   [-77923188462673412909706080/23746129, 828968027924538661366491705732719337520/115714886617]],
  [5,11,41,563,6143,12829,112031,1053259,8217017,8963351,47588759,2029622453,752980632787,4170149484559,76923688313401,81295829742096961,248029087624512283,638913761671529453909,42261539772688701513307318079,7090080655586345884406020570561]],
 [2457216/292825, 271, 1, -1,
  [[3212059793854856513702952, 1782752350595802268391907831667728876],
   [1938643762337481070369013880/121, 79197329308867024258720394888625727608660/1331],
   [7256505233433016167278880, 13450285331290632281413058990209777260],
   [98256876171309500490858678120/24649, 3005165300647567420293494202425639472781980/3869893],
   [-44348650658739400015655578918680/8048569, 299480536494582945565819898348403365927074259580/22833790253],
   [279660894432715624531418940/121, 6029759336479196783066499679164674151000/1331]],
  [5,647,5449,12113,180311,1233641,47618932122341389,144304960405977416999,371919161272748322811,31846466813152540925762501,43495130917775256410341951,1421268025916025394021164256757,30221218916294378933079687400035859,466070296292418937337256963666910853,593111235490722717121841530247097045841]]];}

\\ V1: Lemma (lem:model)
{my(z='z, x='x, t='t, e='e, X='X, Y='Y, h=t^2+t+1, ze=(e-1)^2/(4*e^3), q, o=orb(t));
 chk("disc f_z = 16z(1-27z)", poldisc(fz(z, x), x) == 16*z*(1-27*z));
 chk("factorization of 4h^3-27t^2(t+1)^2", 4*h^3-27*t^2*(t+1)^2 == (t-1)^2*(t+2)^2*(2*t+1)^2);
 chk("D(1/t) = D(-1-t) = D(t)", DD(1/t)==DD(t) && DD(-1-t)==DD(t));
 chk("orbit: closed under 1/t and -1-t, D constant", Set(orb(1/t))==Set(o) && Set(orb(-1-t))==Set(o) && Set(apply(DD, o))==[DD(t)]);
 q = prod(i=1, 6, prod(j=i+1, 6, o[i]-o[j]));
 chk("orbit: six elements for admissible t0", noadm(numerator(q)) && noadm(denominator(q)));
 chk("change of variables", ((2*Y+X+z)/z)^2 - fz(z, -X/z) == 4*(Y*(Y+X+z)-X^3)/z^2);
 chk("roots e_i", [fz(1/DD(t), h/t^2), fz(1/DD(t), h), fz(1/DD(t), h/(t+1)^2)] == [0, 0, 0]);
 chk("f_z(e) = 0 for z = (e-1)^2/(4e^3)", fz(ze, e) == 0);
 q = fz(ze, x)/(x-e);
 chk("disc of f_z/(x-e) is (4e-3) times a square", issquare(poldisc(q, x)/(4*e-3)));
 chk("4e-3 = k^2 for e = h/t^2, k = (t+2)/t; then z = 1/D(t)", 4*h/t^2-3 == ((t+2)/t)^2 && (h/t^2-1)^2/(4*(h/t^2)^3) == 1/DD(t));
 chk("disc f = (u0/h0^3)^2", 16/DD(t)*(1-27/DD(t)) == (U0(t)/h^3)^2);
 chk("line y = 1-x meets y^2 = f_z(x) in 3*(0,1)", (1-x)^2 - fz(z, x) == 4*z*x^3);
 chk("general change of variables", ((2*Y+'a1*X+'a3)/'a3)^2 - fz('a3/'a1^3, -'a1*X/'a3) == 4*(Y^2+'a1*X*Y+'a3*Y-X^3)/'a3^2);
 chk("isomorphism (ax, cy) fixing (0,1) up to sign", polcoef(fz(z, x) - fz('w, 'a*x), 1, x) == 2*'a-2);
 \\ Kubert's family for Z/2 x Z/6: the point (b, bc) = 2*(0,0) of order 3 is moved to (0,0), its tangent to Y = 0
 my(al='al, c=(10-2*al)/(al^2-9), b=c+c^2, EK=ellinit([1-c, -b, -b, 0, 0]), E1, E2);
 chk("Kubert: (b, bc) = 2*(0,0)", ellmul(EK, [0, 0], 2) == [b, b*c] && ellmul(EK, [0, 0], 6) == [0]);
 E1 = ellchangecurve(EK, [1, b, 0, b*c]); E2 = ellchangecurve(E1, [1, 0, E1.a4/E1.a3, 0]);
 chk("Kubert: normal form at the point of order 3", [E2.a2, E2.a4, E2.a6] == [0, 0, 0] && E2.a1 == (al^2-6*al+21)/(al^2-9) && poldisc(al^2-6*al+21) < 0);
 chk("Kubert: z = 1/D((alpha-5)/4)", E2.a3/E2.a1^3 == 1/DD((al-5)/4));
 chk("Kubert: singular parameters", Set(concat(nfroots(, numerator(EK.disc)), nfroots(, denominator(EK.disc)))) == Set([1, 5, 9, 3, -3]) && Set(apply(v -> (v-5)/4, [1, 5, 9, 3, -3])) == BAD);
 done(1, "the model: discriminant of f_z, D and its orbit, change of variables, roots e_i")}

\\ V2: the collinear points (eq:pair) and the factorization of d(s)
{my(z='z, s='s, x='x, T='T, h=s^2+s+1, d=1-DD(s)*z, o=orb(T));
 chk("d(s)(x-1)^2 - f_z(x)", d*(x-1)^2 - fz(z, x) == 4*z*(x-h/s^2)*(x-h)*(x-h/(s+1)^2));
 chk("y-coordinates of P1, P2, P3'", [h/s^2-1, h-1, h/(s+1)^2-1] == [(s+1)/s^2, s*(s+1), -s/(s+1)^2]);
 chk("factorization of d(s)", 1-DD(s)/DD(T) == -T^2*(T+1)^2/H0(T)^3*prod(i=1, 6, s-o[i])/(s^2*(s+1)^2));
 done(2, "points P1, P2, P3' on the twist by d(s); factorization of d(s)")}

\\ V3: the Moebius maps (eq:gamma) and the identities (eq:char)
{my(T='T, x='x, z=1/DD(T), e=[H0(T)/T^2, H0(T), H0(T)/(T+1)^2]);
 chk("gamma: e1 -> e3 -> e2 -> e1", [gam(T, e[1]), gam(T, e[3]), gam(T, e[2])] == [e[3], e[2], e[1]]);
 chk("gamma^-1", gami(T, gam(T, x)) == x && gam(T, gami(T, x)) == x);
 chk("order three", gam(T, gam(T, gam(T, x))) == x && gam(T, x) != x);
 chk("f(gamma(x))", fz(z, gam(T, x)) == fz(z, x)*(-U0(T)/(P6(T)*x-N5(T)))^3);
 chk("f(gamma^-1(x))", fz(z, gami(T, x)) == fz(z, x)*(U0(T)/(P6(T)*x-N4(T)))^3);
 done(3, "gamma permutes the roots; gamma^-1; f(gamma(x)) and f(gamma^-1(x))")}

\\ V4: Q1, Q2 of (eq:Q1Q2) and the points P3, P4 of (eq:P3P4); their y-coordinates are linear in Y1, Y2
{my(T='T, s='s, Y1='Y1, Y2='Y2, z=1/DD(T), h=s^2+s+1, d=1-DD(s)*z, x1=h/s^2, y1=(s+1)/s^2, x3=h/(s+1)^2, y3=-s/(s+1)^2, yP3, yP4);
 chk("-u0(P6 h/s^2 - N5) = Q1/s^2", -U0(T)*(P6(T)*x1-N5(T)) == Q1(T, s)/s^2);
 chk("u0(P6 h/(s+1)^2 - N4) = Q2/(s+1)^2", U0(T)*(P6(T)*x3-N4(T)) == Q2(T, s)/(s+1)^2);
 yP3 = y1*Y1*U0(T)/(s*(P6(T)*x1-N5(T))^2); yP4 = y3*Y2*U0(T)/((s+1)*(P6(T)*x3-N4(T))^2);
 chk("P3 on the twist modulo Y1^2 = Q1", d*(yP3/Y1)^2*Q1(T, s) == fz(z, gam(T, x1)));
 chk("P4 on the twist modulo Y2^2 = Q2", d*(yP4/Y2)^2*Q2(T, s) == fz(z, gami(T, x3)));
 done(4, "Q1, Q2 and the points P3, P4 on the twist by d(s)")}

\\ V5: the values of Q1, Q2 at S0, SA (points o, a), the parametrization (eq:sm), smoothness of C and B
{my(T='T, s='s, m='m, q1=Q1(T, s), q2=Q2(T, s), sm=SM(T, m), o=orb(T), F);
 chk("Q1, Q2 at S0 and SA", Q1(T, S0(T)) == Y0(T)^2 && Q2(T, S0(T)) == AL0(T)^2 && Q1(T, SA(T)) == U0(T)^2 && Q2(T, SA(T)) == U0(T)^2);
 chk("Q1 = A s^2 + B s + B", q1 == CA(T)*s^2+CB(T)*s+CB(T));
 chk("parametrization s(m)", Q1(T, sm) == (Y0(T)+m*(sm-S0(T)))^2);
 F = polcoef(q1, 2, s)*polcoef(q2, 2, s)*poldisc(q1, s)*poldisc(q2, s)*polresultant(q1, q2, s);
 chk("degree 2 and four distinct roots for admissible t0", noadm(F));
 F = prod(i=1, 6, Q1(T, o[i])*Q2(T, o[i]));
 chk("no root in the orbit for admissible t0", noadm(numerator(F)) && noadm(denominator(F)));
 done(5, "points o, a; conic parametrization; C and B smooth, branch points off the orbit")}

\\ V6: Weierstrass model of (B_T, o) and the multiples of a
{my(T='T, m='m, q=Q2(T, SM(T, m))*(m^2-CA(T))^2, a, b, c, e, m0, V0, P);
 my(aa='aa, bb='bb, cc='cc, u='u, v='v, w, R);
 w = wmodel(aa, bb, cc, v^2-(u^4+aa*u^3+bb*u^2+cc*u)); R = wpoint(aa, bb, u, v);
 chk("formulas for the Weierstrass model of a quartic", R[2]^2+w[1]*R[1]*R[2]+w[3]*R[2] == R[1]^3+w[2]*R[1]^2+w[4]*R[1]+w[5] && wback(aa, bb, R) == u);
 chk("quartic in m with leading coefficient alpha0^2", type(q) == "t_POL" && poldegree(q, m) == 4 && polcoef(q, 4, m) == AL0(T)^2);
 q /= AL0(T)^2; a = polcoef(q, 3, m); b = polcoef(q, 2, m); c = polcoef(q, 1, m); e = polcoef(q, 0, m);
 WB = [a, b]; EB = ellinit(wmodel(a, b, c, e));
 m0 = (-U0(T)-Y0(T))/(SA(T)-S0(T)); V0 = U0(T)*(m0^2-CA(T));
 chk("a lies over m = T(T+1)(T^3+3T^2-1)", m0 == T*(T+1)*(T^3+3*T^2-1) && SM(T, m0) == SA(T) && subst(q, m, m0) == (V0/AL0(T))^2);
 PA = wpoint(a, b, m0, V0/AL0(T)); AOK = ellisoncurve(EB, PA);
 chk("a on the model", AOK);
 chk("coefficients: no rational pole", #nfroots(, lcm(apply(denominator, EB[1..5]))) == 0);
 chk("discriminant: no admissible zero or pole", noadm(numerator(EB.disc)) && noadm(denominator(EB.disc)));
 P = PA;
 if(AOK, for(k=1, 12, chk(Str("x(", k, "a): no admissible pole"), P != [0] && noadm(denominator(P[1]))); if(k<12, P = elladd(EB, P, PA))));
 done(6, "Weierstrass model of (B_T, o); k a(t0) != o for k <= 12 and admissible t0")}

\\ V7: S1 of (eq:S1), D1 = p1...p6, independence at T = 2
{my(T='T, F=PF(T), uu=H0(T)^3/(9*T^2*(T+1)^2), ww=3*T*(T+1), d2, z, W, pts);
 chk("-a lies over S1", AOK && SM(T, wback(WB[1], WB[2], ellneg(EB, PA))) == S1(T));
 chk("Q1(S1), Q2(S1) squares", issquare(Q1(T, S1(T))) && issquare(Q2(T, S1(T))));
 chk("d(S1(T))/D1(T) is a square", issquare((1-DD(S1(T))/DD(T))/D1(T)));
 chk("p_i irreducible, distinct, D1 of degree 42", vecmin(apply(polisirreducible, F)) && #Set(F) == 6 && poldegree(D1(T)) == 42);
 chk("p1p2p3 and p4p5p6 in terms of w = D(T)/36", uu == DD(T)/36 && F[1]*F[2]*F[3] == ww^6*(5*uu^3-6*uu^2+12*uu-8) && F[4]*F[5]*F[6] == ww^8*(4*uu^4+9*uu^3+18*uu^2-52*uu+24));
 chk("D1(1/T)D1(T), D1(-1-T)D1(T) squares", issquare(D1(1/T)*D1(T)) && issquare(D1(-1-T)*D1(T)));
 d2 = core(D1(2)); z = 1/DD(2); W = twmodel(z, d2); pts = twpts(z, d2, fourx(2, S1(2)));
 chk("squarefree part of D1(2)", d2 == 442190034568985714);
 chk("T = 2: four independent points (l = 3)", type(pts) == "t_VEC" && tgcd(W, 500)%3 && cert(W, pts, 3, [])[1] == 4);
 done(7, "S1 and D1; four independent points on the twist by D1(T) at T = 2")}

\\ V8: the family E12(tau) with (0,0) of order 12 and t0 = T12(tau); the order is first tested at tau = 3
{my(tau='tau, E=E12(tau), P=[0, 0], F, G, o3=ellorder(E12(3), P) == 12);
 chk("(0,0) has order 12", o3 && ellmul(E, P, 12) == [0] && ellmul(E, P, 6) != [0] && ellmul(E, P, 4) != [0]);
 if(o3, F = ellinit(ellisogeny(E, ellmul(E, P, 6), 1)); G = ellinit([1, 0, 1/DD(T12(tau)), 0, 0]);
   chk("E'/<6P> and E_t0(tau): equal j, trivial twist", F.j == G.j && issquare(F.c6*G.c4/(G.c6*F.c4))));
 done(8, "order 12 on E'_tau; E'_tau/<6P> isomorphic to E_t0(tau) over Q(tau)")}

\\ V9: Fisher's curve
A4 = -4422329901784763147754792226039053294186858800;
A6 = 98943710602886706347390586357680210847183616798063680624530387016000;
TF = 544765/509387;
{my(tau=859/266, E, c);
 EF = ellminimalmodel(E12(tau)); AF = EF[1..5];
 chk("minimal model", AF == [1, 0, 0, A4, A6]);
 chk("torsion Z/12", elltors(EF)[2] == [12]);
 chk("t0", T12(tau) == -1054152/509387 && TF == -1-T12(tau));
 E = ellminimalmodel(ellinit(ellisogeny(EF, ellmul(EF, elltors(EF)[3][1], 6), 1)));
 chk("E/<6P> isomorphic to E_t0", E[1..5] == ellminimalmodel(ellinit([1, 0, 1/DD(TF), 0, 0]))[1..5]);
 c = cert(AF, QF, 5, [47, 61, 101, 103]);
 chk("four points, certificate l = 5", #QF == 4 && c == [4, [47, 61, 101, 103], [60, 60, 120, 120]]);
 done(9, "Fisher's curve: model, torsion, t0 = 544765/509387, rank >= 4 (l = 5; p = 47, 61, 101, 103)")}

\\ V10: d0 of (eq:d0), recomputed as the squarefree part of D1(t0), and the value s1 = S1(t0)
{D0 = sqpart(D1(TF), PD0);
 chk("21 distinct proven primes", #PD0 == 21 && #Set(PD0) == 21 && vecmin(apply(isprime, PD0)));
 chk("squarefree part of D1(t0) is minus the product of the 21 primes", D0 == -vecprod(PD0));
 chk("250 digits", #Str(abs(D0)) == 250);
 chk("s1", S1(TF) == -180796453150160610956091189843722063743785231130620323/174108765880890813939025752811153207346352823000544760);
 done(10, "d0: 21 proven primes, 250 digits, D1(t0)/d0 a square; s1 = S1(t0)")}

\\ V11: the four points (eq:pair), (eq:P3P4) at s = S1(t0) on the twist of E_t0 by d0
{my(z=1/DD(TF), xs=fourx(TF, S1(TF)), W, pts=0, c, sz);
 if(D0, W = twmodel(z, D0); pts = twpts(z, D0, xs));
 chk("f(x_i)/d0 squares", type(pts) == "t_VEC");
 sz = vecmax(apply(x -> max(#Str(abs(numerator(x))), #Str(denominator(x))), xs));
 chk("x_i: about 107 digits", abs(sz-107) <= 1);
 chk("64 points over F_61", D0 && ellinit(W).disc%61 && ellcard(ellinit(W, 61)) == 64);
 c = if(type(pts) == "t_VEC", cert(W, pts, 3, [53, 71, 83, 89]), 0);
 chk("certificate l = 3", c == [4, [53, 71, 83, 89], [60, 84, 96, 84]]);
 chk("certificate l = 5", type(pts) == "t_VEC" && tgcd(W, 500)%5 && cert(W, pts, 5, [53, 101, 103, 127])[1] == 4);
 done(11, "four points on the twist by d0: rank >= 4 (l = 3; p = 53, 71, 83, 89, and l = 5)")}

\\ V12: torsion over K. Torsion injects into E(F_p) at good primes p >= 5 that split in K
{chk("Q(E[2])", core(EF.disc) == 2947271015);
 chk("gcd over split primes", D0 && gcdK(AF, D0, 3000) == 12);
 done(12, "Q(E[2]) = Q(sqrt 2947271015); gcd of #E(F_p), p <= 3000 split in K, is 12")}

\\ V13: Table (tab:ties). ETIES keeps [minimal model, d, primes] for V14
ETIES = List();
{my(t='t, e=[-4*(t^2+t+1)/t^2, -4*(t^2+t+1), -4*(t^2+t+1)/(t+1)^2]/DD(t), cl=[[t^2-1, -(2*t+1)], [1-t^2, -t*(t+2)], [2*t+1, t*(t+2)]]);
 chk("square classes in the proof of Lemma (lem:torsion)(a)", vecmin(vector(3, i, my(j=i%3+1, k=j%3+1, u=[min(j, k), max(j, k)]); issquare((e[i]-e[u[1]])/cl[i][1]) && issquare((e[i]-e[u[2]])/cl[i][2]))));
 foreach(TIES, r, my(t0=r[1], z=1/DD(t0), E=ellminimalmodel(ellinit([1, 0, z, 0, 0])), a=E[1..5], pr=r[6], d, W, pts);
   chk("torsion", elltors(E)[2] == [6, 2]);
   chk("six points, l = 5", #r[5] == 6 && cert(a, r[5], 5, [])[1] == 6);
   chk("proven primes", #Set(pr) == #pr && vecmin(apply(isprime, pr)));
   d = sqpart(D1(t0), pr);
   chk("squarefree part d: digits and sign", d == r[3]*vecprod(pr) && #Str(abs(d)) == r[2]);
   pts = 0; if(d, W = twmodel(z, d); pts = twpts(z, d, fourx(t0, S1(t0))));
   chk("four points on the twist", type(pts) == "t_VEC");
   if(type(pts) == "t_VEC",
     chk("l = 3", tgcd(W, 500)%3 && cert(W, pts, 3, [])[1] == 4);
     chk("l = 5", tgcd(W, 500)%5 && cert(W, pts, 5, [])[1] == 4));
   chk("six classes", !vecmax(apply(c -> issquare(d*c) || issquare(-d*c), [t0^2-1, 2*t0+1, t0*(t0+2)])));
   chk("gcd over split primes", d && gcdK(a, d, 3000) == 12);
   listput(ETIES, [E, d, pr]));
 done(13, "the five curves of the table: torsion, rank >= 6 over Q (l = 5), d, rank >= 4 on the twist (l = 3, 5), torsion over K")}

\\ V14: root numbers of the twists; the known primes are passed to the factoring engine
{addprimes(PD0);
 chk("Fisher", D0 && ellrootno(etwist(EF, D0)) == -1);
 for(i=1, #TIES, my(E=ETIES[i][1], d=ETIES[i][2]); addprimes(ETIES[i][3]); chk(Str("row ", i), d && ellrootno(etwist(E, d)) == TIES[i][4]));
 done(14, "root numbers: -1 for the twist of Fisher's curve; last column of the table")}

\\ V15: the curve (eq:z3z6); z3z6check prints its own line and returns 1 on success
\\ Z/3 x Z/6 over K = Q(sqrt(-3)) at t = 119/228: exact torsion and rank >= 3 + 3 (exact mod-5 certificate)
z3z6check()={
  my(m=119, n=228, X=m^3, Y=n^3, A=24*Y^2+60*X*Y-3*X^2, B=144*Y*(Y-X)^3, ok=1, g=0,
     E=ellinit([0,A,0,B,0]), EK=ellinit([0,A,0,B,0],nfinit('y^2+3)), s=Mod('y,'y^2+3),
     U=4*(Y-X)^2, V=-12*n^2*(m^2+m*n+n^2)^2, T3=[U,U*(X+8*Y)], S3=[V,s*V*m*(m^2-2*m*n+4*n^2)],
     ab=[1,-1,0,-881901590850179284399871806314,-231078418642782209358716579718394845827064780],
     ac=[1,0,0,-35704886043702459868525844826,-2489857895359948008540014613002834476044444],
     xb=[-744306404075124, -281517192786282006804/373321,
       275106071922006457186207286233005760191672372562155881505839776669722815542060254504931/147346770936228856061551874710313077622588227005326907274505435202175681],
     xc=[-28817291218511876759100541541400684/282972692315327074225, -20892622605559203445008504/210213997081,
       1861880553887190570443951346982404/1116196317528705625]);
  \\ E[3] and (0,0) over K; torsion injects into E(F_p) (p split) and E(F_{p^2}) (p inert)
  ok = ok && ellisoncurve(EK,T3) && ellisoncurve(EK,S3) && ellmul(EK,T3,3)==[0] && ellmul(EK,S3,3)==[0] && U!=V;
  forprime(p=5,200, if(E.disc%p, my(a=ellap(E,p)); g=gcd(g, if(p%3==1, p+1-a, (p+1)^2-a^2))));
  ok = ok && g==18 && elltors(EK)[2]==[6,3];
  \\ ab = E/<(0,0)> (2-isogenous over Q), ac = twist of E by -3, both as minimal models
  ok = ok && ellminimalmodel(ellinit([0,-2*A,0,A^2-4*B,0]))[1..5]==ab && ellminimalmodel(ellinit([0,-3*A,0,9*B,0]))[1..5]==ac;
  \\ three points on each: F_5-rank 3 of the images in E(F_p)/5 over primes p with 5 || #E(F_p)
  foreach([[ab,xb],[ac,xc]], c, my(Ea=ellinit(c[1]), P=[], M=matrix(0,3), d=1);
    foreach(c[2], x, my(z=ellordinate(Ea,x)); if(#z, P=concat(P,[[x,z[1]]])); d=lcm(d,denominator(x)));
    if(#P<3, ok=0; next);
    ok = ok && elltors(Ea)[1]%5 && matdet(ellheightmatrix(Ea,P))>1;
    forprime(p=7,1000, if(matsize(M)[1]==3, break); if(Ea.disc%p==0 || d%p==0, next);
      my(Ep=ellinit(c[1]*Mod(1,p)), N=ellcard(Ep), Q, G=[0], r);
      if(valuation(N,5)!=1, next);
      Q=vector(3,i,ellmul(Ep,P[i]*Mod(1,p),N/5)); for(i=1,3, if(Q[i]!=[0], G=Q[i]));
      if(G==[0], next);
      r=vector(3,i,if(Q[i]==[0],0,elllog(Ep,Q[i],G,5)));
      if(matrank(Mod(matconcat([M;r]),5))>matsize(M)[1], M=matconcat([M;r])));
    ok = ok && matsize(M)[1]==3);
  print(if(ok,"CHECK Z3xZ6: PASS","CHECK Z3xZ6: FAIL")); ok};
{chk("z3z6check", z3z6check());
 done(15, "curve with torsion Z/3 x Z/6 over Q(sqrt -3): torsion, rank >= 3 over Q and >= 3 on the twist by -3 (l = 5)")}

\\ V16: concluding remarks: a square value of d(s), the sign of d(s1), and D1 modulo powers of 3
{my(T='T, X='X, e=[2,2,2,3,3,3], r=[2,2,1,1,1,1], P=PF(1+3*X), t0=27/11, s=22/17);
 chk("square value", 1-DD(s)/DD(t0) == (140/221)^2 && Q1(t0, s) < 0 && Q2(t0, s) < 0);
 chk("d(s1) < 0", 1-DD(S1(TF))/DD(TF) < 0);
 chk("D1(0), D1(-1)", D1(0) == 20 && D1(-1) == 20);
 chk("D1(1/T)", D1(1/T)*T^42 == D1(T));
 for(i=1, 6, chk(Str("p", i, "(1+3X)"), denominator(content(P[i]/3^e[i])) == 1 && lift(Mod(P[i]/3^e[i], 3)) == r[i]));
 chk("3^15", lift(Mod(D1(1+3*X)/3^15, 3)) == 1);
 done(16, "concluding remarks: d(s) = (140/221)^2 at t0 = 27/11, s = 22/17; d(s1) < 0; D1 is not a square in Q_3")}

\\ negative control: a dependent set of points and a wrong prime in d0 must be rejected
{my(Qb=QF, pb=PD0, c1, c2);
 Qb[4] = elladd(EF, QF[1], QF[2]); pb[2] = 43;
 c1 = cert(AF, Qb, 5, [47, 61, 101, 103])[1] < 4 && cert(AF, Qb, 5, [])[1] == 3;
 c2 = sqpart(D1(TF), pb) == 0;
 if(!(c1 && c2), FAILS++);
 print("control: ", if(c1 && c2, "detected", "NOT DETECTED"), " (R4 replaced by R1+R2: rank 3; 47 replaced by 43 in d0: not the squarefree part)")}

{my(v=version());
 print(if(FAILS, Str("FAILED: ", FAILS, " of ", NCHK, " checks or the control"), Str("ALL ", NCHK, " CHECKS OK, control detected")),
   "; PARI/GP ", v[1], ".", v[2], ".", v[3], "; time ", getabstime()-T0, " ms")}
quit
