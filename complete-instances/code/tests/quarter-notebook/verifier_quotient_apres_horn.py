"""§60. Repérage dans les triplets seuls, égalités vérifiées sur table et 2-SAT.
Aucun solveur SAT ni liste des blocs d'origine ne sont utilisés par la recherche.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import networkx as nx


class Liens:
    def __init__(self,n):
        self.p=list(range(n))
        self.w=[1]*n
        self.taille=[1]*n
    def lire(self,i):
        if self.p[i]!=i:
            j,s=self.lire(self.p[i])
            self.p[i]=j
            self.w[i]*=s
        return self.p[i],self.w[i]
    def lier(self,i,j,r):
        a,b=self.lire(i)
        c,d=self.lire(j)
        if a==c:
            if b*d!=r: raise ValueError('incompatible')
            return False
        if self.taille[a]<self.taille[c]: a,c=c,a
        self.p[c]=a
        self.taille[a]+=self.taille[c]
        self.w[c]=b*r*d
        return True


def blocs(triplets,n):
    # Connecter les trois triplets de chaque cycle de longueur six de l'incidence.
    adj=[{} for _ in range(n)]
    for h,cl in enumerate(triplets):
        for i,j in combinations(cl,2):
            assert j not in adj[i]
            adj[i][j]=adj[j][i]=h
    g=Liens(len(triplets))
    for h,cl in enumerate(triplets):
        for i,j in combinations(cl,2):
            for k in adj[i].keys() & adj[j].keys():
                if k not in cl:
                    g.lier(h,adj[i][k],1)
                    g.lier(h,adj[j][k],1)
    pieces=defaultdict(list)
    for h in range(len(triplets)): pieces[g.lire(h)[0]].append(h)
    return list(pieces.values()),list(map(len,adj))


def compacter(triplets,n):
    pieces,deg=blocs(triplets,n)
    liens=Liens(n)
    retire=set()
    certificats=[]
    # 8192 configurations simultanées par vecteurs binaires.
    taille=1<<13
    total=(1<<taille)-1
    bits=[(total//((1<<(1<<i))+1))<<(1<<i) for i in range(13)]
    for h in pieces:
        if len(h)!=15: continue
        occ=Counter(i for a in h for i in triplets[a])
        if len(occ)!=13: continue
        ports=[i for i in occ if 2*occ[i]<deg[i]]
        if len(ports)!=4: continue
        ordre=ports+[i for i in occ if i not in ports]
        masques=dict(zip(ordre,bits))
        ok=total
        for a in h:
            x,y,z=(masques[i] for i in triplets[a])
            ok &= (x^y)|(x^z)
        if not ok or any(ok & (bits[0]^bits[j]) for j in (1,2,3)): continue
        indice=(ok & -ok).bit_length()-1
        for i in ports[1:]: liens.lier(ports[0],i,1)
        certificats.append((ordre,indice))
        retire.update(h)
    return liens,certificats,[cl for j,cl in enumerate(triplets) if j not in retire]


def reduire(liens,reste):
    while True:
        reduction=False
        actifs=[]
        for cl in reste:
            m={}
            for i in cl:
                a,b=liens.lire(i)
                if a in m and b!=m[a]: break
                m[a]=b
            else:
                if len(m)==1: raise ValueError('triplet forcé monochrome')
                if len(m)==2:
                    (x,s),(y,t)=m.items()
                    reduction |= liens.lier(x,y,-s*t)
                else: actifs.append(cl)
        reste=actifs
        if not reduction: return reste


def binaires(t,fixes):
    """Étendre exactement une affectation partielle rencontrant tous les triplets."""
    g=nx.DiGraph()
    for cl in t:
        valeurs={fixes[i]*s for i,s in cl if i in fixes}
        if len(valeurs)>1: continue
        if not valeurs: return None
        a=-next(iter(valeurs))
        l=[(i,s*a) for i,s in cl if i not in fixes]
        if not l: return None
        (i,u),(j,v)=l[0],l[-1]
        g.add_edge((i,-u),(j,v))
        g.add_edge((j,-v),(i,u))
    sol=dict(fixes)
    condensation=nx.condensation(g)
    for h in reversed(list(nx.topological_sort(condensation))):
        cc=condensation.nodes[h]['members']
        for i,u in cc:
            if (i,-u) in cc:return None
            sol.setdefault(i,u)
    if not all(len({sol[i]*s for i,s in cl if i in sol})==2 for cl in t): return None
    return sol


def resoudre_morceaux(cnf,poids,attache,n,verbose=False):
    """Séparer après retrait de l'attache puis viser la 2-SAT par morceau.
    Au plus n essais locaux par morceau. None recouvre aussi la limite de budget.
    """
    g=nx.Graph()
    for cl in cnf:
        g.add_edges_from(combinations((i for i,s in cl if i!=attache),2))
    loc={i:k for k,c in enumerate(nx.connected_components(g)) for i in c}
    morceaux=defaultdict(list)
    for cl in cnf:
        morceaux[next(loc[i] for i,s in cl if i!=attache)].append(cl)
    resultat={} if attache is None else {attache:1}
    chiffres=[]
    for clauses in morceaux.values():
        libre=[cl for cl in clauses if all(i!=attache for i,s in cl)]
        choix=[]
        while libre:
            deg=Counter(i for cl in libre for i,s in cl)
            i=max(deg,key=lambda j:(deg[j],poids[j],-j))
            choix.append(i)
            if len(choix)>=n.bit_length():
                if verbose: print("plafond dépassé",len(choix),n.bit_length()-1)
                return None
            libre=[cl for cl in libre if all(j!=i for j,s in cl)]
        for nb,val in enumerate(product((1,-1),repeat=len(choix)),1):
            fixes=dict(zip(choix,val))
            if attache is not None:fixes[attache]=1
            r=binaires(clauses,fixes)
            if r is not None:
                resultat.update(r)
                chiffres.append((len(choix),nb))
                break
        else:return None
    if verbose:print('morceaux, classes fixées et essais',chiffres)
    return resultat


def chercher(t,s,verbose=False,morceaux=False):
    n=len(s)
    try:
        l,cert,brut=compacter(t,n)
        reste=reduire(l,brut)
        # Essayer de coordonner les répétitions satisfaites dans l'état initial.
        motifs=defaultdict(list)
        for cl in reste: motifs[tuple(sorted(l.lire(i)[0] for i in cl))].append(cl)
        for cles in motifs.values():
            if len(cles)<2:continue
            for i,j,k in cles:
                if s[i]==s[j]==s[k]:continue
                l.lier(i,j,s[i]*s[j])
                l.lier(i,k,s[i]*s[k])
        reste=reduire(l,reste)
    except ValueError:
        return None
    cnf=Counter(tuple(sorted(l.lire(i) for i in cl)) for cl in reste)
    poids=Counter()
    for cl,m in cnf.items():
        for i,u in cl: poids[i]+=m
    occ=defaultdict(set)
    for cl in brut:
        for i in cl:
            j,u=l.lire(i)
            occ[j].add(u*s[i])
    if verbose:
        print('blocs',len(cert),'triplets extérieurs',len(brut),'quotient',len(poids),len(cnf),
              'poids',Counter(poids.values()),'conflits de classe',sum(len(x)>1 for x in occ.values()))
    inc=[i for i,v in occ.items() if len(v)>1]
    if len(inc)>1: return None
    def relever(z):
        y=[u*z.get(j,1) for j,u in map(l.lire,range(n))]
        for ordre,index in cert:
            signe=y[ordre[0]]*(1 if index&1 else -1)
            for r,i in enumerate(ordre): y[i]=signe*(1 if (index>>r)&1 else -1)
        assert all(len({y[i] for i in cl})==2 for cl in t)
        return y
    # Une classe conflictuelle, deux polarités. Essayer tous les seuils de fréquence.
    for sig in (-1,1):
        for seuil in sorted(set(poids.values())|{0},reverse=True):
            fixes={i:next(iter(v)) if len(v)==1 else sig for i,v in occ.items() if poids[i]>=seuil}
            z=binaires(cnf,fixes)
            if z is None:continue
            if verbose: print('succès au seuil',seuil)
            return relever(z)
    if morceaux:
        z=resoudre_morceaux(cnf,poids,inc[0] if inc else None,n,verbose)
        if z is not None:return relever(z)
    return None


def proposer_coupe(triplets,s,morceaux=True):
    """Renvoie (mode, sommets, coût signé) ou None. Aucune conclusion en cas d'abstention."""
    from verifier_bascule_collective_horn import fermeture
    t=list(triplets)
    u=fermeture(t,s)
    if u:
        mode="Horn"
    else:
        y=chercher(t,s,morceaux=morceaux)
        if y is None:return None
        mode="quotient"
        u=bytearray(a!=b for a,b in zip(s,y))
    cout=sum((1 if s[i]!=s[j] else -1) for cl in t for i,j in combinations(cl,2) if u[i]!=u[j])
    if cout>=0:return None
    return mode,tuple(i for i,v in enumerate(u) if v),cout


def chercher_par_modes(triplets,s):
    """Triplets positifs linéaires, quatre apparitions par bit, état de signes ±1.
    Une réponse None est une abstention. Aucun témoin ni aucune partition en entrée.
    """
    from verifier_onde_et_flot_signe import chercher as diffuser_et_couper, cout
    t=list(triplets)
    if not cout(t,s):return None
    candidat=proposer_coupe(t,s)
    if candidat is not None:return candidat
    y,info=diffuser_et_couper(t,s,ancrer=True)
    if y is None:return None
    variation=2*(cout(t,y)-cout(t,s))
    if variation>=0 or variation!=info[3]:return None
    return 'diffusion',tuple(i for i,v in enumerate(y) if v!=s[i]),variation


if __name__=='__main__':
    from verifier_barriere_un_seul_conflit import construire
    from verifier_bascule_collective_horn import deguise
    tous=list(product((1,-1),(2,-2),(3,-3)))
    for i in [0,1,7,8]:
        cnf=tous[:i]+tous[i+1:]
        f,s,_,_,_=construire(cnf)
        t,v=deguise(f,s,712+i)
        y=chercher(t,v,True)
        assert (y is not None)==(i in (0,7))
        test=proposer_coupe(t,v,morceaux=False)
        if i in (0,7):
            assert test[2]==-2 and test[0]==('quotient' if i==0 else 'Horn')
        else: assert test is None
        if i<8:
            modele={abs(k):1 if k<0 else -1 for k in tous[i]}
            fp,_,temoin,_,_=construire(cnf,modele)
            assert all(len({temoin[k] for k in cl})==2 for p in fp for cl in p)
        print('motif retiré',tous[i] if i<8 else None,'coupe',sum(x!=a for x,a in zip(y,v)) if y else 'abstention')
    rng=Random(576)
    for _ in range(160):
        n=7
        t=[tuple((i,rng.choice((-1,1))) for i in rng.sample(range(n),3)) for _ in range(14)]
        fixes={cl[0][0]:rng.choice((-1,1)) for cl in t}
        y=binaires(t,fixes)
        attendu=any(all(x[i]==v for i,v in fixes.items()) and
                    all(len({x[i]*s for i,s in cl})==2 for cl in t)
                    for x in product((1,-1),repeat=n))
        assert (y is not None)==attendu
    print('160 prolongements binaires contre les tables complètes.')

    for k in (1,7):
        cnf=[tuple((1 if l>0 else -1)*(abs(l)+3*j) for l in cl)
             for j in range(k) for cl in tous[:1]+tous[2:]]
        f,s,_,_,_=construire(cnf)
        t,v=deguise(f,s,712+k)
        assert chercher(t,v) is None
        y=chercher(t,v,True,morceaux=True)
        assert y and all(len({y[i] for i in cl})==2 for cl in t)
        print(k,'groupes,',len(v),'bits et',len(t),'triplets, coupe',sum(a!=b for a,b in zip(y,v)))
        if k==1:
            test=chercher_par_modes(t,v)
            assert test[2]==-2

    # Contrôle négatif sur une autre famille, avec témoin de degré et de coupe.
    from verifier_onde_et_flot_signe import variante, verifier, cout, chercher as diffuser_et_couper
    t,_=variante()
    v=(1,-1,-1,1,-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,-1,1,1,-1,1,1)
    assert min(verifier(t,v))==5 and cout(t,v)==1 and proposer_coupe(t,v) is None
    y,info=diffuser_et_couper(t,v,True)
    assert cout(t,y)==0 and info[1:5]==(14,-2,-2,16)
    mode,groupe,valeur=chercher_par_modes(t,v)
    assert (mode,len(groupe),valeur)==('diffusion',16,-2)
    print("24 sommets, abstention du quotient, succès de la diffusion au temps 14.")
