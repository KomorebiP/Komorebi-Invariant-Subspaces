# Resolved preparation failure

The first atomic driver launch overlapped with a preparatory Lake dependency checkout and failed on a Git index lock before any local proof module was compiled. The source and lock were not bypassed or altered. After the preparatory command completed, a full replay in a new output directory passed. The final result is in `../lean-atomic/status.json`. These files preserve the initial failure exactly.
