import os, sys, ctypes, itertools
os.environ["NUMBA_NUM_THREADS"]="8"
k=ctypes.windll.kernel32; k.SetPriorityClass(k.GetCurrentProcess(),0x00004000)
import numpy as np, numba as nb
sys.path.insert(0,'.')
from theory import Q_full
Q=np.array(Q_full(3),np.int64)
masks=np.array([sum(1<<x for x in c) for c in itertools.combinations(range(8),4)],np.int64)
@nb.njit(parallel=True)
def run(Q,masks):
    tot=8**8
    out=np.zeros(tot,np.int8)
    for g in nb.prange(tot):
        f=np.zeros(8,np.int64); rr=np.int64(g)
        for x in range(8):
            f[x]=rr%8; rr=rr//8
        best=99
        for ci in range(masks.shape[0]):
            C=masks[ci]; s=0; b=0
            for x in range(8):
                if (C>>f[x])&1:
                    if (C>>x)&1: s+=1
                    else: b+=1
            if Q[s,b]<best: best=Q[s,b]
        out[g]=best
    return out
o=run(Q,masks)
print("n=3 all 8^8 maps, histogram of delta (definitional table):",np.bincount(o).tolist())
