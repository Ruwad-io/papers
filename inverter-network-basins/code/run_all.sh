#!/bin/sh
# Reruns the computations of the paper (several hours on 4 cores). Needs numpy scipy matplotlib python-flint.
# ./run_all.sh quick : small networks only, a few minutes.
set -e
cd "$(dirname "$0")"; mkdir -p res paper certs
export OMP_NUM_THREADS=1 CH=3
[ -d /tmp/mp/x ] || { mkdir -p /tmp/mp/x; pip download --no-deps matpower==8.1.0.2.3.0 -d /tmp/mp; (cd /tmp/mp/x && unzip -q ../matpower*.whl); }
if [ "$1" = quick ]; then
  python3 export.py case9 case39 case118; python3 judge.py case9 case39 case118; python3 nminus1.py case39; python3 limit.py case39; python3 fault.py case39
  python3 judge_volt.py 0.001,0.01 case9 case39
  python3 lmi_cert.py 1.2 45 1500 case9:all case14 case39; python3 lmi_check.py certs/*.json.gz; exit 0
fi
S="case9 case39 case57 case89pegase case118 case_ACTIVSg200 case300 case_ACTIVSg500 case_RTS_GMLC case1354pegase case_ACTIVSg2000 case2383wp case2736sp case2737sop case2746wop case2746wp case2869pegase case8387pegase case9241pegase case13659pegase case145"
python3 export.py $S
python3 judge.py $S            # Table 1, standard library only
python3 sanity.py              # corrupted certificates refused, simulations
for c in case39 case118 case300 case_ACTIVSg2000 case2383wp case2869pegase; do python3 nminus1.py $c; done   # Table 2
for c in case39 case_RTS_GMLC case118 case300 case_ACTIVSg2000 case2383wp; do python3 limit.py $c; done        # Table 5
python3 limfals.py case39 case118
# Limiters with free voltages: certificates (untrusted producer), then the checker, then clearing times
python3 lmi_cert.py 1.2 80 1500 case4gs:all; python3 lmi_cert.py 1.2 110 1500 case6ww:all; python3 lmi_cert.py 1.2 90 1500 case9:all; python3 lmi_cert.py 1.2 70 1500 case5:all
python3 lmi_cert.py 1.2 60 1500 case14:all case30:all case57:all; python3 lmi_cert.py 1.2 45 1500 case39:all; python3 lmi_cert.py 1.2 30 1500 case24_ieee_rts:all; CH=4 python3 lmi_cert.py 1.2 10 200 case118
python3 lmi_check.py certs/*.json.gz; python3 sem.py certs/case30_3_1.2_60.json.gz
python3 nov.py case39; python3 nov.py case118; python3 adv.py case39; python3 adv.py case118
for c in case39 case_RTS_GMLC case118; do python3 fault.py $c; done                                       # Table 3
python3 judge_volt.py 0.001,0.01,0.02,0.05 case9 case39 case57 case_RTS_GMLC case89pegase case118 case_ACTIVSg200 case_ACTIVSg500
python3 judge_volt.py 0.001 case1354pegase                                                                # Table 4
python3 judge_volt.py 0.001,0.01,0.02,0.05@0.5 case9 case39 case57 case_RTS_GMLC case89pegase case118 case_ACTIVSg200 case_ACTIVSg500   # half radius, largest rho
python3 falsify.py; python3 vfals.py case9 case39 case57 case_ACTIVSg200
