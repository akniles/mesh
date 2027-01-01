"""Frozen diagnostic: prepared oriented path, one transition, k=1, R=0.
Candidate is a list of positive offsets into a prelearned right-hand list.
No code loading, no survivor information. Keep existing links, accept all.
"""
from itertools import combinations
import json
from functools import lru_cache

@lru_cache(None)
def cases(n):
    return [set(range(n))-gone for mask in range(1<<n)
            if all(not(mask>>i & 1 and mask>>(i+2) & 1) for i in range(n-2))
            for gone in [{i for i in range(n) if mask>>i & 1}]]

def check(offsets, sizes):
    assert all(type(x) is int and x>=2 for x in offsets)
    assert len(set(offsets))==len(offsets)
    total=bad=peak=0
    witness=None
    for n in sizes:
        adj=[set() for _ in range(n)]
        for u in range(n):
            for d in (1,*offsets):
                if u+d<n:
                    adj[u].add(u+d);adj[u+d].add(u)
        peak=max(peak,max(map(len,adj)))
        for live in cases(n):
            total+=1
            seen=set(); queue=list(sorted(live)[:1])
            while queue:
                x=queue.pop()
                if x not in seen:
                    seen.add(x);queue.extend((adj[x]&live)-seen)
            if seen!=live:
                bad+=1
                witness=witness or (n,sorted(set(range(n))-live))
    return dict(offsets=offsets,cases=total,failures=bad,first=witness,
                extra_id_slots=len(offsets),peak_dials=len(offsets),peak_degree=peak)

if __name__=='__main__':
    train=[check(c,range(3,10)) for r in range(5) for c in combinations(range(2,6),r)]
    best=next(x for x in train if not x['failures'])  # sorted by dial count
    print('train',len(train),best)
    for c in [(),(2,),best['offsets']]:
        print('validation',json.dumps(check(c,range(10,15))))
    assert check((2,),[4])['first']==(4,[1,2])
    assert not check((2,3),range(3,15))['failures']
