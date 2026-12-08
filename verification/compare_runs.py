#!/usr/bin/env python3
"""Compare the logs of several runs of the seven GAP programs, ignoring timing fields.

usage:  python3 compare_runs.py DIR1 DIR2 [DIR3 ...]
Each DIR contains Table1.log ... Table7.log (output of  gap -A -q TableK.g > TableK.log).
For every table the script extracts the computed facts (all values except wall-clock/CPU times)
and reports whether the sets of facts of the directories are identical.
Exit status 0 if all tables agree, 1 otherwise."""
import sys, re, collections

def norm(s):
    s = s.replace('\\\n', '')
    return re.sub(r'\s+', ' ', s).strip()

def strip_tail_nums(line, k):
    # strip k trailing numeric list entries before the closing bracket(s): ", a, b, c ]" -> " ]"
    pat = r'(?:, \d+){%d} \]$' % k
    return re.sub(pat, ' ]', line)

def facts_new(path):
    out = open(path, errors='replace').read()
    txt = norm(re.sub(r'\\\n', '', out))
    lines = [norm(x) for x in re.sub(r'\\\n', '', out).split('\n')]
    F = []
    for mm in re.finditer(r'(NAMED_POLYCYCLIC_COVER_RESULT|POLYCYCLIC_COVER_RESULT) rec\((.*?) \)(?= |$)', txt):
        body = re.sub(r'elapsedMilliseconds := \d+,? ?', '', mm.group(2))
        F.append(mm.group(1) + ' ' + norm(body))
    cur = ''
    for l in lines:
        if l.startswith('NAMED|'):
            _, p, rec = l.split('|', 2)
            F.append('NAMED|%s|%s' % (p, re.sub(r'(?:, \d+){3} \] \]$', ' ] ]', rec)))
        elif l.startswith('SCAN|'):
            F.append('SCAN|' + strip_tail_nums(l[5:], 3))
        elif l.startswith('DONE|'):
            F.append(l)
        elif l.startswith('COVER|'):
            F.append('COVER|' + strip_tail_nums(l[6:], 1))
        elif l.startswith('TENSOR_RESULT|'):
            cur = '|'.join(l.split('|')[1:3])
            F.append(re.sub(r'\|\d+$', '', l))
        elif l.startswith(('TENSOR_INVARIANTS|', 'J2_INVARIANTS|')):
            F.append(l.split('|')[0] + '|' + cur + '|' + l.split('|', 1)[1])
        elif l.startswith(('RECID|', 'COVER_ID|', 'R_BETAF|')):
            F.append(l)
        elif l.startswith('R_COVER|'):
            F.append(re.sub(r'\|ms=\d+$', '', l))
        elif l.startswith('COVER_IDENT|'):
            F.append('|'.join(l.split('|')[:-2]))
        elif l.startswith('NAMEDID|'):
            f = l.split('|')  # NAMEDID|p|name|n|idg|N|ncand|ids|filter|iso|class|exp|rank|Z
            F.append('NAMEDID|' + '|'.join([f[1]] + f[2:8] + f[10:]))
        elif l.startswith('Q1ISO|'):
            if 'total wall_s' in l: continue
            F.append(re.sub(r'\|wall_s\|[\d.]+', '', l))
    return F

def main():
    dirs = sys.argv[1:]
    if len(dirs) < 2: sys.exit(__doc__)
    ok_all = True
    for k in range(1, 8):
        F = [collections.Counter(facts_new('%s/Table%d.log' % (d, k))) for d in dirs]
        expected = [12, 82, 334, 19, 8, 33, 16][k-1]
        same = all(sum(f.values()) == expected and f == F[0] for f in F)
        ok_all &= same
        print('Table %d: facts per directory %s -> %s' % (k, [sum(f.values()) for f in F], 'identical' if same else 'DIFFERENT'))
        if not same:
            for i, f in enumerate(F[1:], 1):
                for x in sorted(F[0] - f)[:3]: print('   only in %s: %s' % (dirs[0], x[:150]))
                for x in sorted(f - F[0])[:3]: print('   only in %s: %s' % (dirs[i], x[:150]))
    print('ALL TABLES IDENTICAL (timing-free)' if ok_all else 'DIFFERENCES FOUND')
    sys.exit(0 if ok_all else 1)

main()
